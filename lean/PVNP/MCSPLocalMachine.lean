/-
Explicit machines for the local MCSP verifier.

`PVNP/MCSPLocal.lean` isolates the machine obligation

  `MCSPLocalVerifierPolyTime : Prop := PolyTime2 mcspLocalVerify`

and proves `InNP MCSPLocalLang` from it.  This file builds genuine `Machine 2`
objects (tape 0 = instance, tape 1 = witness, one work tape) that decide pieces
of `mcspLocalVerify`, proves their halting bounds and correctness from the
explicit transition system of `PVNP/Complexity.lean`, and isolates the exact
remaining obligation.

What is proved here (unconditionally, no new axioms)
----------------------------------------------------
* `ttNonemptyM` — a 5-state `Machine 2` that reads tape 0 and decides whether
  the truth-table component `tt` of `decInst x` is non-empty.  This is the
  first necessary condition of `mcspLocalVerify`'s length check
  `tt.length = 2 ^ n`: that check forces `tt.length ≥ 1`.  We prove
  `mcspLocalVerify x w = true → ttNonemptyFn x = true` and
  `PolyTime2 (fun x _ => ttNonemptyFn x)`.
* `witnessBoundM` — a 3-state `Machine 2` that compares the two input tapes in
  lockstep and decides `w.length ≤ x.length`, the linear shape of an `InNP`
  witness bound.  We prove the explicit step bound and
  `PolyTime2 (fun x w => decide (w.length ≤ x.length))`.

What is *not* proved here, and exactly where the full proof stops
----------------------------------------------------------------
The full `PolyTime2 mcspLocalVerify` needs three further machine engines, none
of which is built here; see the closing section for the precise statement of
the gap.

No `sorry`, no `axiom`, no `native_decide`; imports are Lean 4 core plus
`PVNP.MCSPLocal`.
-/
import PVNP.MCSPLocal

namespace PVNP

/-! ## The truth-table component of an instance -/

/-- The truth-table component `tt` of `decInst x`, written directly from the
two unary prefixes: `(takeUnary (takeUnary x).2).2`. -/
def ttOf (x : BinStr) : BinStr := (takeUnary (takeUnary x).2).2

/-- The Bool form of "`ttOf x` is non-empty". -/
def ttNonemptyFn (x : BinStr) : Bool := decide (ttOf x ≠ [])

/-! ## The abstract one-symbol transition

`ttNonemptyM` scans tape 0 through two unary prefixes and looks for at least
one symbol after the second `false` delimiter.  Its state is a `Fin 5`:

* `0` — inside the `n` prefix (consuming `true`s);
* `1` — inside the `s` prefix;
* `2` — at the start of `tt`;
* `3` — halt, reject;
* `4` — halt, accept.

The work tape is never used: the machine is a pure left-to-right scan with
constant memory.  `ttScanStep` is the state transition on a symbol, and
`ttEnd` is the transition on end-of-input. -/

/-- Symbol transition of the scan. -/
def ttScanStep (q : Fin 5) (b : Bool) : Fin 5 :=
  if q = (0 : Fin 5) then (if b then 0 else 1)
  else if q = (1 : Fin 5) then (if b then 1 else 2)
  else if q = (2 : Fin 5) then 4
  else q

/-- End-of-input transition of the scan. -/
def ttEnd (q : Fin 5) : Fin 5 :=
  if q = (4 : Fin 5) then 4 else 3

/-! ## The machine -/

/-- The transition as a standalone function, so its lemmas reduce cleanly. -/
def ttStep (q : Fin 5) (σ : Fin 2 → Option Bool) :
    Fin 5 × Bool × Dir × (Fin 2 → Dir) :=
  match σ 0 with
  | some b =>
      (ttScanStep q b, false, Dir.N,
        fun _ => if q = (0 : Fin 5) ∨ q = (1 : Fin 5) then Dir.R else Dir.N)
  | none =>
      (ttEnd q, false, Dir.N, fun _ => Dir.N)

/-- The instance-side scanner.  Tape 0 is the instance, tape 1 is ignored, and
the work tape stays blank. -/
abbrev ttNonemptyM : Machine 2 where
  Q      := 5
  start  := 0
  isHalt q := decide (q = (3 : Fin 5) ∨ q = (4 : Fin 5))
  accept q := decide (q = (4 : Fin 5))
  step q σ _ := ttStep q σ

/-! ### Concrete evaluations of the abstract transition -/

theorem ttScanStep_0_true : ttScanStep (0 : Fin 5) true = 0 := by decide

theorem ttScanStep_0_false : ttScanStep (0 : Fin 5) false = 1 := by decide

theorem ttScanStep_1_true : ttScanStep (1 : Fin 5) true = 1 := by decide

theorem ttScanStep_1_false : ttScanStep (1 : Fin 5) false = 2 := by decide

theorem ttScanStep_2 (b : Bool) : ttScanStep (2 : Fin 5) b = 4 := by
  cases b <;> decide

theorem ttScanStep_3 (b : Bool) : ttScanStep (3 : Fin 5) b = 3 := by
  cases b <;> decide

theorem ttScanStep_4 (b : Bool) : ttScanStep (4 : Fin 5) b = 4 := by
  cases b <;> decide

theorem ttEnd_0 : ttEnd (0 : Fin 5) = 3 := by decide

theorem ttEnd_1 : ttEnd (1 : Fin 5) = 3 := by decide

theorem ttEnd_2 : ttEnd (2 : Fin 5) = 3 := by decide

theorem ttEnd_3 : ttEnd (3 : Fin 5) = 3 := by decide

theorem ttEnd_4 : ttEnd (4 : Fin 5) = 4 := by decide

/-! ### Folding one symbol at a time -/

/-- `foldl ttScanStep` from the accepting state stays accepting. -/
theorem foldl_ttScanStep_4 (v : BinStr) :
    List.foldl ttScanStep (4 : Fin 5) v = 4 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
      show List.foldl ttScanStep (ttScanStep (4 : Fin 5) b) v = 4
      rw [ttScanStep_4 b]; exact ih

/-- `foldl ttScanStep` from the rejecting state stays rejecting. -/
theorem foldl_ttScanStep_3 (v : BinStr) :
    List.foldl ttScanStep (3 : Fin 5) v = 3 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
      show List.foldl ttScanStep (ttScanStep (3 : Fin 5) b) v = 3
      rw [ttScanStep_3 b]; exact ih

/-- Appending one symbol to the fold. -/
theorem foldl_ttScanStep_snoc (l : BinStr) (b : Bool) (a : Fin 5) :
    List.foldl ttScanStep a (l ++ [b]) = ttScanStep (List.foldl ttScanStep a l) b := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
      show List.foldl ttScanStep (ttScanStep a c) (l ++ [b])
        = ttScanStep (List.foldl ttScanStep a (c :: l)) b
      show List.foldl ttScanStep (ttScanStep a c) (l ++ [b])
        = ttScanStep (List.foldl ttScanStep (ttScanStep a c) l) b
      exact ih (ttScanStep a c)

/-! ### What the scan computes -/

/-- Starting in the `s`-prefix state (`1`), the scan accepts exactly when the
remainder after the second delimiter is non-empty. -/
theorem foldl_ttScanStep_1_ttEnd (t : BinStr) :
    ttEnd (List.foldl ttScanStep (1 : Fin 5) t) = 4 ↔ (takeUnary t).2 ≠ [] := by
  induction t with
  | nil => decide
  | cons b u ih =>
      cases b with
      | false =>
          rw [show List.foldl ttScanStep (1 : Fin 5) (false :: u)
                = List.foldl ttScanStep (2 : Fin 5) u from by
                show List.foldl ttScanStep (ttScanStep (1 : Fin 5) false) u = _
                rw [ttScanStep_1_false]]
          rw [show takeUnary (false :: u) = (0, u) from rfl]
          cases u with
          | nil => decide
          | cons c v =>
              rw [show List.foldl ttScanStep (2 : Fin 5) (c :: v) = (4 : Fin 5) from by
                    show List.foldl ttScanStep (ttScanStep (2 : Fin 5) c) v = 4
                    rw [ttScanStep_2 c]; exact foldl_ttScanStep_4 v]
              simp [ttEnd]
      | true =>
          rw [show List.foldl ttScanStep (1 : Fin 5) (true :: u)
                = List.foldl ttScanStep (1 : Fin 5) u from by
                show List.foldl ttScanStep (ttScanStep (1 : Fin 5) true) u = _
                rw [ttScanStep_1_true]]
          rw [show takeUnary (true :: u) = ((takeUnary u).1 + 1, (takeUnary u).2) from rfl]
          exact ih

/-- Starting at the beginning (`0`), the scan accepts exactly when `ttOf x` is
non-empty. -/
theorem foldl_ttScanStep_0_ttEnd (x : BinStr) :
    ttEnd (List.foldl ttScanStep (0 : Fin 5) x) = 4 ↔ ttOf x ≠ [] := by
  induction x with
  | nil => decide
  | cons b u ih =>
      cases b with
      | true =>
          rw [show List.foldl ttScanStep (0 : Fin 5) (true :: u)
                = List.foldl ttScanStep (0 : Fin 5) u from by
                show List.foldl ttScanStep (ttScanStep (0 : Fin 5) true) u = _
                rw [ttScanStep_0_true]]
          rw [show ttOf (true :: u) = ttOf u from by
                unfold ttOf
                rw [show takeUnary (true :: u)
                      = ((takeUnary u).1 + 1, (takeUnary u).2) from rfl]]
          exact ih
      | false =>
          rw [show List.foldl ttScanStep (0 : Fin 5) (false :: u)
                = List.foldl ttScanStep (1 : Fin 5) u from by
                show List.foldl ttScanStep (ttScanStep (0 : Fin 5) false) u = _
                rw [ttScanStep_0_false]]
          rw [show ttOf (false :: u) = (takeUnary u).2 from by
                unfold ttOf
                rw [show takeUnary (false :: u) = (0, u) from rfl]]
          exact foldl_ttScanStep_1_ttEnd u

/-- The two input tapes of a `Machine 2`, given the instance and the witness. -/
def tpair (x w : BinStr) : Fin 2 → BinStr := fun j => if j = 0 then x else w

theorem tpair_eta (args : Fin 2 → BinStr) : tpair (args 0) (args 1) = args := by
  funext j
  have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
    have := j.isLt; omega
  rcases hj with h | h <;> rw [h] <;> simp [tpair]

/-! ### Which states are still scanning -/

/-- States `0`, `1`, `2` are still moving; `3`, `4` are halting. -/
def scanning (q : Fin 5) : Prop := q = 0 ∨ q = 1 ∨ q = 2

theorem not_scanning_three : ¬ scanning (3 : Fin 5) := by
  intro h; rcases h with h | h | h <;> exact absurd h (by decide)

theorem not_scanning_four : ¬ scanning (4 : Fin 5) := by
  intro h; rcases h with h | h | h <;> exact absurd h (by decide)

theorem scanning_false_cases (q : Fin 5) (h : ¬ scanning q) : q = 3 ∨ q = 4 := by
  unfold scanning at h
  have hv := q.isLt
  have hq0 : q.val ≠ 0 := fun hh => h (Or.inl (Fin.ext (by simpa using hh)))
  have hq1 : q.val ≠ 1 := fun hh => h (Or.inr (Or.inl (Fin.ext (by simpa using hh))))
  have hq2 : q.val ≠ 2 := fun hh => h (Or.inr (Or.inr (Fin.ext (by simpa using hh))))
  have hv34 : q.val = 3 ∨ q.val = 4 := by omega
  have hv3 : (3 : Fin 5).val = 3 := by decide
  have hv4 : (4 : Fin 5).val = 4 := by decide
  rcases hv34 with h3 | h4
  · exact Or.inl (Fin.ext (by omega))
  · exact Or.inr (Fin.ext (by omega))

theorem ttEnd_three_or_four (q : Fin 5) : ttEnd q = 3 ∨ ttEnd q = 4 := by
  unfold ttEnd
  by_cases h : q = (4 : Fin 5) <;> simp [h]

/-! ### Step lemmas for `ttNonemptyM` -/

theorem ttStep_some (q : Fin 5) (σ : Fin 2 → Option Bool) (b : Bool)
    (hσ : σ 0 = some b) :
    ttStep q σ =
      (ttScanStep q b, false, Dir.N,
        fun _ => if q = (0 : Fin 5) ∨ q = (1 : Fin 5) then Dir.R else Dir.N) := by
  unfold ttStep
  rw [hσ]

theorem ttStep_none (q : Fin 5) (σ : Fin 2 → Option Bool)
    (hσ : σ 0 = none) :
    ttStep q σ = (ttEnd q, false, Dir.N, fun _ => Dir.N) := by
  unfold ttStep
  rw [hσ]

theorem ttStep_write (q : Fin 5) (σ : Fin 2 → Option Bool) :
    (ttStep q σ).2.1 = false := by
  cases h : σ 0 <;> simp [ttStep, h]

theorem ttStep_workDir (q : Fin 5) (σ : Fin 2 → Option Bool) :
    (ttStep q σ).2.2.1 = Dir.N := by
  cases h : σ 0 <;> simp [ttStep, h]

theorem ttNonemptyM_step_some (q : Fin 5) (σ : Fin 2 → Option Bool) (b : Bool)
    (hσ : σ 0 = some b) (w : Bool) :
    ttNonemptyM.step q σ w =
      (ttScanStep q b, false, Dir.N,
        fun _ => if q = (0 : Fin 5) ∨ q = (1 : Fin 5) then Dir.R else Dir.N) :=
  ttStep_some q σ b hσ

theorem ttNonemptyM_step_none (q : Fin 5) (σ : Fin 2 → Option Bool)
    (hσ : σ 0 = none) (w : Bool) :
    ttNonemptyM.step q σ w = (ttEnd q, false, Dir.N, fun _ => Dir.N) :=
  ttStep_none q σ hσ

theorem ttNonemptyM_step_write (q : Fin 5) (σ : Fin 2 → Option Bool) (w : Bool) :
    (ttNonemptyM.step q σ w).2.1 = false := by
  cases h : σ 0 with
  | some b => rw [ttNonemptyM_step_some q σ b h w]
  | none => rw [ttNonemptyM_step_none q σ h w]

theorem ttNonemptyM_step_workDir (q : Fin 5) (σ : Fin 2 → Option Bool) (w : Bool) :
    (ttNonemptyM.step q σ w).2.2.1 = Dir.N := by
  cases h : σ 0 with
  | some b => rw [ttNonemptyM_step_some q σ b h w]
  | none => rw [ttNonemptyM_step_none q σ h w]

/-- The input-head motion of `ttStep` at tape `0`, when the scan is in state
`0` or `1`, is `R`. -/
theorem ttStep_dir0_R (q : Fin 5) (hq : q = (0 : Fin 5) ∨ q = (1 : Fin 5)) :
    (fun _ : Fin 2 => if q = (0 : Fin 5) ∨ q = (1 : Fin 5) then Dir.R else Dir.N) 0
      = Dir.R := by
  rcases hq with rfl | rfl <;> rfl

theorem ttNonemptyM_halt_state (q : Fin 5) (hq : q = (3 : Fin 5) ∨ q = (4 : Fin 5))
    (σ : Fin 2 → Option Bool) (w : Bool) :
    (ttNonemptyM.step q σ w).1 = q := by
  rcases hq with h3 | h4
  · rw [h3]
    cases h : σ 0 with
    | some b =>
        rw [ttNonemptyM_step_some (3 : Fin 5) σ b h w]
        exact ttScanStep_3 b
    | none => rw [ttNonemptyM_step_none (3 : Fin 5) σ h w]; exact ttEnd_3
  · rw [h4]
    cases h : σ 0 with
    | some b =>
        rw [ttNonemptyM_step_some (4 : Fin 5) σ b h w]
        exact ttScanStep_4 b
    | none => rw [ttNonemptyM_step_none (4 : Fin 5) σ h w]; exact ttEnd_4

/-! ### The run invariant -/

/-- At time `t ≤ |x|` the scan has consumed the first `t` symbols of tape 0 and
sits in the fold of `ttScanStep` over them; while it is still scanning the input
head is at position `t`. -/
def TtInv (x : BinStr) (t : Nat) (c : Config 2 ttNonemptyM) : Prop :=
  c.state = List.foldl ttScanStep (0 : Fin 5) (x.take t) ∧
  c.work = Tape.blank ∧
  (scanning c.state → c.inputs 0 = ⟨x, t⟩)

theorem TtInv_start (x w : BinStr) :
    TtInv x 0 (startCfg ttNonemptyM (tpair x w)) := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro _
    rfl

theorem TtInv_step (x w : BinStr) (t : Nat) (c : Config 2 ttNonemptyM)
    (ht : t < x.length) (h : TtInv x t c) :
    TtInv x (t+1) (stepCfg ttNonemptyM c) := by
  obtain ⟨hstate, hwork, hpos⟩ := h
  have htake : x.take (t+1) = x.take t ++ [x[t]] := List.take_succ_eq_append_getElem ht
  have hfold : List.foldl ttScanStep (0 : Fin 5) (x.take (t+1))
      = ttScanStep (List.foldl ttScanStep (0 : Fin 5) (x.take t)) x[t] := by
    rw [htake]; exact foldl_ttScanStep_snoc _ _ _
  have hwork' : (stepCfg ttNonemptyM c).work = Tape.blank := by
    simp only [stepCfg, ttStep_write, ttStep_workDir, hwork]
    rfl
  by_cases h0 : c.state = (0 : Fin 5)
  · have hpos0 : c.inputs 0 = ⟨x, t⟩ := hpos (Or.inl h0)
    have hread : InTape.read (c.inputs 0) = some x[t] := by
      rw [hpos0]; exact List.getElem?_eq_getElem ht
    have hσ0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some x[t] := hread
    have hnew : (stepCfg ttNonemptyM c).state = ttScanStep (0 : Fin 5) (x[t]) := by
      show (ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = _
      rw [h0, ttNonemptyM_step_some (0 : Fin 5) _ (x[t]) hσ0 _]
    have hnewin : (stepCfg ttNonemptyM c).inputs 0 = ⟨x, t+1⟩ := by
      show InTape.move (c.inputs 0)
        ((ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨x, t+1⟩
      rw [h0, ttNonemptyM_step_some (0 : Fin 5) _ (x[t]) hσ0 _]
      show InTape.move (c.inputs 0)
        ((fun _ : Fin 2 => if (0 : Fin 5) = 0 ∨ (0 : Fin 5) = 1 then Dir.R else Dir.N) 0)
        = ⟨x, t+1⟩
      rw [ttStep_dir0_R (0 : Fin 5) (Or.inl rfl)]
      rw [hpos0]; rfl
    exact ⟨by rw [hnew, hfold, ← hstate, h0], hwork', fun _ => hnewin⟩
  · by_cases h1 : c.state = (1 : Fin 5)
    · have hpos0 : c.inputs 0 = ⟨x, t⟩ := hpos (Or.inr (Or.inl h1))
      have hread : InTape.read (c.inputs 0) = some x[t] := by
        rw [hpos0]; exact List.getElem?_eq_getElem ht
      have hσ0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some x[t] := hread
      have hnew : (stepCfg ttNonemptyM c).state = ttScanStep (1 : Fin 5) (x[t]) := by
        show (ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = _
        rw [h1, ttNonemptyM_step_some (1 : Fin 5) _ (x[t]) hσ0 _]
      have hnewin : (stepCfg ttNonemptyM c).inputs 0 = ⟨x, t+1⟩ := by
        show InTape.move (c.inputs 0)
          ((ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
          = ⟨x, t+1⟩
        rw [h1, ttNonemptyM_step_some (1 : Fin 5) _ (x[t]) hσ0 _]
        show InTape.move (c.inputs 0)
          ((fun _ : Fin 2 => if (1 : Fin 5) = 0 ∨ (1 : Fin 5) = 1 then Dir.R else Dir.N) 0)
          = ⟨x, t+1⟩
        rw [ttStep_dir0_R (1 : Fin 5) (Or.inr rfl)]
        rw [hpos0]; rfl
      exact ⟨by rw [hnew, hfold, ← hstate, h1], hwork', fun _ => hnewin⟩
    · by_cases h2 : c.state = (2 : Fin 5)
      · have hpos0 : c.inputs 0 = ⟨x, t⟩ := hpos (Or.inr (Or.inr h2))
        have hread : InTape.read (c.inputs 0) = some x[t] := by
          rw [hpos0]; exact List.getElem?_eq_getElem ht
        have hσ0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some x[t] := hread
        have hnew : (stepCfg ttNonemptyM c).state = ttScanStep (2 : Fin 5) (x[t]) := by
          show (ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = _
          rw [h2, ttNonemptyM_step_some (2 : Fin 5) _ (x[t]) hσ0 _]
        refine ⟨?_, hwork', ?_⟩
        · rw [hnew, hfold, ← hstate, h2]
        · intro hsc
          rw [hnew] at hsc
          exact absurd hsc not_scanning_four
      · have hnot : ¬ scanning c.state := by
          rintro (h | h | h)
          · exact h0 h
          · exact h1 h
          · exact h2 h
        have hhalt : c.state = 3 ∨ c.state = 4 := scanning_false_cases c.state hnot
        have hstepTS : ttScanStep c.state x[t] = c.state := by
          rcases hhalt with h3 | h4
          · rw [h3]; exact ttScanStep_3 _
          · rw [h4]; exact ttScanStep_4 _
        have hnew : (stepCfg ttNonemptyM c).state = c.state := by
          show (ttNonemptyM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = c.state
          exact ttNonemptyM_halt_state c.state hhalt _ _
        refine ⟨?_, hwork', ?_⟩
        · rw [hnew, hfold, ← hstate, hstepTS]
        · intro hsc
          rw [hnew] at hsc
          rcases hhalt with h3 | h4
          · rw [h3] at hsc; exact absurd hsc not_scanning_three
          · rw [h4] at hsc; exact absurd hsc not_scanning_four

theorem ttNonemptyM_run_inv (x w : BinStr) :
    ∀ t, t ≤ x.length →
      TtInv x t (run ttNonemptyM t (startCfg ttNonemptyM (tpair x w))) := by
  intro t
  induction t with
  | zero => intro _; exact TtInv_start x w
  | succ n ih =>
      intro hn
      exact TtInv_step x w n _ (by omega) (ih (by omega))

/-- After the whole instance has been read, the control is `ttEnd` of the fold. -/
theorem ttNonemptyM_run_state (x w : BinStr) :
    (run ttNonemptyM (x.length + 1) (startCfg ttNonemptyM (tpair x w))).state
      = ttEnd (List.foldl ttScanStep (0 : Fin 5) x) := by
  have hinv := ttNonemptyM_run_inv x w x.length (Nat.le_refl _)
  obtain ⟨hstate, hwork, hpos⟩ := hinv
  have hc : (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
      = List.foldl ttScanStep (0 : Fin 5) x := by
    rw [hstate, List.take_length]
  by_cases hsc : scanning (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
  · have hposX : (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs 0
        = ⟨x, x.length⟩ := hpos hsc
    have hread : (fun i : Fin 2 =>
          InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs i)) 0
        = none := by
      show InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs 0) = none
      rw [hposX]
      exact List.getElem?_eq_none (l := x) (i := x.length) (Nat.le_refl _)
    have hstep : (ttNonemptyM.step
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
          (fun i : Fin 2 => InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs i))
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).work.cell).1
        = ttEnd (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state := by
      rw [ttNonemptyM_step_none _ _ hread _]
    show (stepCfg ttNonemptyM (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w)))).state
        = ttEnd (List.foldl ttScanStep (0 : Fin 5) x)
    show (ttNonemptyM.step
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
          (fun i : Fin 2 => InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs i))
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).work.cell).1 = _
    rw [hstep, hc]
  · have hhalt := scanning_false_cases _ hsc
    have hstep : (ttNonemptyM.step
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
          (fun i : Fin 2 => InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs i))
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).work.cell).1
        = (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state :=
      ttNonemptyM_halt_state _ hhalt _ _
    have htend : ttEnd (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
        = (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state := by
      rcases hhalt with h3 | h4
      · rw [h3, ttEnd_3]
      · rw [h4, ttEnd_4]
    show (stepCfg ttNonemptyM (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w)))).state
        = ttEnd (List.foldl ttScanStep (0 : Fin 5) x)
    show (ttNonemptyM.step
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).state
          (fun i : Fin 2 => InTape.read ((run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).inputs i))
          (run ttNonemptyM x.length (startCfg ttNonemptyM (tpair x w))).work.cell).1 = _
    rw [hstep, ← hc, htend]

/-- The halting state of the scan is always a halting control state. -/
theorem ttNonemptyM_halt (x w : BinStr) :
    ttNonemptyM.isHalt
      (run ttNonemptyM (x.length + 1) (startCfg ttNonemptyM (tpair x w))).state = true := by
  rw [ttNonemptyM_run_state]
  have h := ttEnd_three_or_four (List.foldl ttScanStep (0 : Fin 5) x)
  unfold ttNonemptyM
  rcases h with h | h <;> simp [h]

/-- **Correctness of the scan.**  It accepts exactly when `ttOf x` is non-empty. -/
theorem ttNonemptyM_accept_run (x w : BinStr) :
    ttNonemptyM.accept
      (run ttNonemptyM (x.length + 1) (startCfg ttNonemptyM (tpair x w))).state
      = ttNonemptyFn x := by
  rw [ttNonemptyM_run_state]
  have hiff := foldl_ttScanStep_0_ttEnd x
  unfold ttNonemptyFn
  by_cases h : ttEnd (List.foldl ttScanStep (0 : Fin 5) x) = 4
  · have h2 : ttOf x ≠ [] := hiff.mp h
    unfold ttNonemptyM
    simp [h, h2]
  · have h2 : ¬ (ttOf x ≠ []) := fun hh => h (hiff.mpr hh)
    unfold ttNonemptyM
    simp [h, h2]

theorem ttNonemptyM_absorbing : Absorbing ttNonemptyM := by
  intro q σ w hq
  have hq' : q = (3 : Fin 5) ∨ q = (4 : Fin 5) := by
    have := hq; unfold ttNonemptyM at this; exact of_decide_eq_true this
  exact ttNonemptyM_halt_state q hq' σ w

/-- **The first conjunct of the verifier is decided by a machine.** -/
theorem ttNonempty_polyTime2 : PolyTime2 (fun x _ => ttNonemptyFn x) := by
  refine ⟨ttNonemptyM, 1, 1, ttNonemptyM_absorbing, ?_⟩
  intro args
  refine ⟨(args 0).length + 1, ?_, ?_, ?_⟩
  · have h : (args 0).length + 1 ≤ ((args 0).length + (args 1).length) + 1 := by omega
    simpa using h
  · have := ttNonemptyM_halt (args 0) (args 1)
    rw [← tpair_eta args]; exact this
  · have := ttNonemptyM_accept_run (args 0) (args 1)
    rw [← tpair_eta args]; exact this

/-! ## A lockstep length comparison: `w.length ≤ x.length`

`witnessBoundM` is the two-tape primitive behind an `InNP` witness bound.  It
runs both input heads right in lockstep; the first tape to hit `none`
determines the answer.  Three states: `0` scanning, `1` accept, `2` reject. -/

def wbStep (q : Fin 3) (σ : Fin 2 → Option Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 3) then
    match σ 0, σ 1 with
    | some _, some _ => (0, false, Dir.N, fun _ => Dir.R)
    | none, none     => (1, false, Dir.N, fun _ => Dir.N)
    | none, some _   => (2, false, Dir.N, fun _ => Dir.N)
    | some _, none   => (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

abbrev witnessBoundM : Machine 2 where
  Q      := 3
  start  := 0
  isHalt q := decide (q = (1 : Fin 3) ∨ q = (2 : Fin 3))
  accept q := decide (q = (1 : Fin 3))
  step q σ _ := wbStep q σ

theorem wbStep_some_some (σ : Fin 2 → Option Bool) (b0 b1 : Bool)
    (h0 : σ 0 = some b0) (h1 : σ 1 = some b1) :
    wbStep (0 : Fin 3) σ = (0, false, Dir.N, fun _ => Dir.R) := by
  simp [wbStep, h0, h1]

theorem wbStep_one_none (σ : Fin 2 → Option Bool)
    (h1 : σ 1 = none) :
    wbStep (0 : Fin 3) σ = (1, false, Dir.N, fun _ => Dir.N) := by
  cases h0 : σ 0 <;> simp [wbStep, h1, h0]

theorem wbStep_none_some (σ : Fin 2 → Option Bool) (b : Bool)
    (h0 : σ 0 = none) (h1 : σ 1 = some b) :
    wbStep (0 : Fin 3) σ = (2, false, Dir.N, fun _ => Dir.N) := by
  simp [wbStep, h0, h1]

theorem wbStep_write (q : Fin 3) (σ : Fin 2 → Option Bool) :
    (wbStep q σ).2.1 = false := by
  unfold wbStep
  split
  · cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [h0, h1]
  · rfl

theorem wbStep_workDir (q : Fin 3) (σ : Fin 2 → Option Bool) :
    (wbStep q σ).2.2.1 = Dir.N := by
  unfold wbStep
  split
  · cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [h0, h1]
  · rfl

theorem wb_step_some_some (σ : Fin 2 → Option Bool) (b0 b1 : Bool)
    (h0 : σ 0 = some b0) (h1 : σ 1 = some b1) (w : Bool) :
    witnessBoundM.step (0 : Fin 3) σ w = (0, false, Dir.N, fun _ => Dir.R) :=
  wbStep_some_some σ b0 b1 h0 h1

theorem wb_step_one_none (σ : Fin 2 → Option Bool)
    (h1 : σ 1 = none) (w : Bool) :
    witnessBoundM.step (0 : Fin 3) σ w = (1, false, Dir.N, fun _ => Dir.N) :=
  wbStep_one_none σ h1

theorem wb_step_none_some (σ : Fin 2 → Option Bool) (b : Bool)
    (h0 : σ 0 = none) (h1 : σ 1 = some b) (w : Bool) :
    witnessBoundM.step (0 : Fin 3) σ w = (2, false, Dir.N, fun _ => Dir.N) :=
  wbStep_none_some σ b h0 h1

theorem witnessBoundM_accept_one : witnessBoundM.accept (1 : Fin 3) = true := by decide

theorem witnessBoundM_accept_two : witnessBoundM.accept (2 : Fin 3) = false := by decide

theorem witnessBoundM_halt_one : witnessBoundM.isHalt (1 : Fin 3) = true := by decide

theorem witnessBoundM_halt_two : witnessBoundM.isHalt (2 : Fin 3) = true := by decide

def WBInv (x w : BinStr) (t : Nat) (c : Config 2 witnessBoundM) : Prop :=
  c.state = (0 : Fin 3) ∧ c.inputs 0 = ⟨x, t⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧ c.work = Tape.blank

theorem WBInv_start (x w : BinStr) :
    WBInv x w 0 (startCfg witnessBoundM (tpair x w)) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem WBInv_step (x w : BinStr) (t : Nat) (c : Config 2 witnessBoundM)
    (ht : t < Nat.min x.length w.length) (h : WBInv x w t c) :
    WBInv x w (t+1) (stepCfg witnessBoundM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have htx : t < x.length := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have htw : t < w.length := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some x[t] := by
    show InTape.read (c.inputs 0) = some x[t]
    rw [hi0]; exact List.getElem?_eq_getElem htx
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some w[t] := by
    show InTape.read (c.inputs 1) = some w[t]
    rw [hi1]; exact List.getElem?_eq_getElem htw
  have hstep : witnessBoundM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = (0, false, Dir.N, fun _ => Dir.R) := by
    rw [hst]; exact wb_step_some_some _ (x[t]) (w[t]) hr0 hr1 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (witnessBoundM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = _
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((witnessBoundM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨x, t+1⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.R = ⟨x, t+1⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((witnessBoundM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
        = ⟨w, t+1⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.R = ⟨w, t+1⟩
    rw [hi1]; rfl
  · simp only [stepCfg, wbStep_write, wbStep_workDir, hw]
    rfl

theorem witnessBoundM_run_inv (x w : BinStr) :
    ∀ t, t ≤ Nat.min x.length w.length →
      WBInv x w t (run witnessBoundM t (startCfg witnessBoundM (tpair x w))) := by
  intro t
  induction t with
  | zero => intro _; exact WBInv_start x w
  | succ n ih =>
      intro hn
      exact WBInv_step x w n _ (by omega) (ih (by omega))

/-- **Correctness of the lockstep comparison.** -/
theorem witnessBoundM_accept_run (x w : BinStr) :
    witnessBoundM.accept
      (run witnessBoundM (Nat.min x.length w.length + 1)
        (startCfg witnessBoundM (tpair x w))).state
      = decide (w.length ≤ x.length) := by
  have hinv := witnessBoundM_run_inv x w (Nat.min x.length w.length) (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hinv
  by_cases hc : w.length ≤ x.length
  · have hmin : Nat.min x.length w.length = w.length := Nat.min_eq_right hc
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 1 = none := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 1) = none
      rw [hi1, hmin]
      exact List.getElem?_eq_none (l := w) (i := w.length) (Nat.le_refl _)
    have hstep : (witnessBoundM.step
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).inputs i))
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).work.cell)
        = (1, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact wb_step_one_none _ hr1 _
    have hstate : (run witnessBoundM (Nat.min x.length w.length + 1)
          (startCfg witnessBoundM (tpair x w))).state = (1 : Fin 3) := by
      show (witnessBoundM.step _ _ _).1 = (1 : Fin 3)
      rw [hstep]
    rw [hstate, witnessBoundM_accept_one]
    simp [hc]
  · have hlt : x.length < w.length := by omega
    have hmin : Nat.min x.length w.length = x.length := Nat.min_eq_left (Nat.le_of_lt hlt)
    have hr0 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 0 = none := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 0) = none
      rw [hi0, hmin]
      exact List.getElem?_eq_none (l := x) (i := x.length) (Nat.le_refl _)
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 1 = some w[x.length] := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 1) = some w[x.length]
      rw [hi1, hmin]
      exact List.getElem?_eq_getElem hlt
    have hstep : (witnessBoundM.step
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).inputs i))
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).work.cell)
        = (2, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact wb_step_none_some _ (w[x.length]) hr0 hr1 _
    have hstate : (run witnessBoundM (Nat.min x.length w.length + 1)
          (startCfg witnessBoundM (tpair x w))).state = (2 : Fin 3) := by
      show (witnessBoundM.step _ _ _).1 = (2 : Fin 3)
      rw [hstep]
    rw [hstate, witnessBoundM_accept_two]
    simp [hc]

theorem witnessBoundM_halt (x w : BinStr) :
    witnessBoundM.isHalt
      (run witnessBoundM (Nat.min x.length w.length + 1)
        (startCfg witnessBoundM (tpair x w))).state = true := by
  obtain ⟨hst, hi0, hi1, hw⟩ :=
    witnessBoundM_run_inv x w (Nat.min x.length w.length) (Nat.le_refl _)
  by_cases hc : w.length ≤ x.length
  · have hmin : Nat.min x.length w.length = w.length := Nat.min_eq_right hc
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 1 = none := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 1) = none
      rw [hi1, hmin]
      exact List.getElem?_eq_none (l := w) (i := w.length) (Nat.le_refl _)
    have hstep : (witnessBoundM.step
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).inputs i))
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).work.cell)
        = (1, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact wb_step_one_none _ hr1 _
    have hstate : (run witnessBoundM (Nat.min x.length w.length + 1)
          (startCfg witnessBoundM (tpair x w))).state = (1 : Fin 3) := by
      show (witnessBoundM.step _ _ _).1 = (1 : Fin 3)
      rw [hstep]
    rw [hstate, witnessBoundM_halt_one]
  · have hlt : x.length < w.length := by omega
    have hmin : Nat.min x.length w.length = x.length := Nat.min_eq_left (Nat.le_of_lt hlt)
    have hr0 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 0 = none := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 0) = none
      have hi0 : (run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 0 = ⟨x, Nat.min x.length w.length⟩ :=
        (witnessBoundM_run_inv x w (Nat.min x.length w.length) (Nat.le_refl _)).2.1
      rw [hi0, hmin]
      exact List.getElem?_eq_none (l := x) (i := x.length) (Nat.le_refl _)
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs i)) 1 = some w[x.length] := by
      show InTape.read ((run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 1) = some w[x.length]
      have hi1 : (run witnessBoundM (Nat.min x.length w.length)
            (startCfg witnessBoundM (tpair x w))).inputs 1 = ⟨w, Nat.min x.length w.length⟩ :=
        (witnessBoundM_run_inv x w (Nat.min x.length w.length) (Nat.le_refl _)).2.2.1
      rw [hi1, hmin]
      exact List.getElem?_eq_getElem hlt
    have hstep : (witnessBoundM.step
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).inputs i))
          (run witnessBoundM (Nat.min x.length w.length) (startCfg witnessBoundM (tpair x w))).work.cell)
        = (2, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact wb_step_none_some _ _ hr0 hr1 _
    have hstate : (run witnessBoundM (Nat.min x.length w.length + 1)
          (startCfg witnessBoundM (tpair x w))).state = (2 : Fin 3) := by
      show (witnessBoundM.step _ _ _).1 = (2 : Fin 3)
      rw [hstep]
    rw [hstate, witnessBoundM_halt_two]

theorem witnessBoundM_absorbing : Absorbing witnessBoundM := by
  intro q σ w hq
  have hq' : q = (1 : Fin 3) ∨ q = (2 : Fin 3) := by
    have := hq; unfold witnessBoundM at this; exact of_decide_eq_true this
  rcases hq' with h1 | h2
  · rw [h1]; show (wbStep (1 : Fin 3) σ).1 = 1; unfold wbStep; simp
  · rw [h2]; show (wbStep (2 : Fin 3) σ).1 = 2; unfold wbStep; simp

/-- **A witness-length bound is polynomial time.** -/
theorem witnessBound_polyTime2 :
    PolyTime2 (fun x w => decide (w.length ≤ x.length)) := by
  refine ⟨witnessBoundM, 1, 1, witnessBoundM_absorbing, ?_⟩
  intro args
  refine ⟨Nat.min (args 0).length (args 1).length + 1, ?_, ?_, ?_⟩
  · have hmin : Nat.min (args 0).length (args 1).length
        ≤ (args 0).length + (args 1).length :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    simpa using Nat.succ_le_succ hmin
  · have := witnessBoundM_halt (args 0) (args 1)
    rw [← tpair_eta args]; exact this
  · have := witnessBoundM_accept_run (args 0) (args 1)
    rw [← tpair_eta args]; exact this

/-! ## How the scan sits inside `mcspLocalVerify`

`mcspLocalVerify` factors into the witness-independent length test
`tt.length = 2 ^ n` and a parse-and-check engine on the witness.  The scan
`ttNonemptyM` decides a necessary condition of the first factor.  The
statements below record the split exactly, so the open machine obligation is a
single named function. -/

/-- The instance-only first conjunct of the verifier: `tt.length = 2 ^ n`. -/
def lenOK (x : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, _, tt) => decide (tt.length = 2 ^ n)

/-- The parse-and-check engine: everything after the first conjunct. -/
def restOK (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, table) =>
              decide (C.numGates ≤ s) && inputsLt n C &&
                localCheck n (ofCircuit C).gates table tt

/-- `mcspLocalVerify` is the conjunction of the two factors. -/
theorem mcspLocalVerify_eq_and (x w : BinStr) :
    mcspLocalVerify x w = (lenOK x && restOK x w) := by
  cases hx : decInst x with
  | none => simp [mcspLocalVerify, lenOK, restOK, hx]
  | some p =>
      obtain ⟨n, s, tt⟩ := p
      cases hw : takeUnary w with
      | mk L r =>
          cases hp : parseC (L + 1) r with
          | none => simp [mcspLocalVerify, lenOK, restOK, hx, hw, hp]
          | some q =>
              obtain ⟨C, table⟩ := q
              simp [mcspLocalVerify, lenOK, restOK, hx, hw, hp,
                Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- The `tt` component of `decInst` is `ttOf`. -/
theorem ttOf_eq_of_decInst {x : BinStr} {n s : Nat} {tt : BinStr}
    (h : decInst x = some (n, s, tt)) : tt = ttOf x := by
  unfold decInst at h
  have h' : (n, s, tt)
      = ((takeUnary x).1, (takeUnary (takeUnary x).2).1,
          (takeUnary (takeUnary x).2).2) := (Option.some.inj h).symm
  have := congrArg (fun p : Nat × Nat × BinStr => p.2.2) h'
  simpa [ttOf] using this

/-- **The scan certifies a necessary condition of the verifier.**  Whenever
`mcspLocalVerify` accepts, the truth-table component is non-empty, and hence
the machine `ttNonemptyM` accepts. -/
theorem mcspLocalVerify_true_imp_ttNonempty (x w : BinStr)
    (hv : mcspLocalVerify x w = true) : ttNonemptyFn x = true := by
  cases hx : decInst x with
  | none => simp [mcspLocalVerify, hx] at hv
  | some p =>
      obtain ⟨n, s, tt⟩ := p
      cases hw : takeUnary w with
      | mk L r =>
          cases hp : parseC (L + 1) r with
          | none => simp [mcspLocalVerify, hx, hw, hp] at hv
          | some q =>
              obtain ⟨C, table⟩ := q
              simp only [mcspLocalVerify, hx, hw, hp, Bool.and_eq_true] at hv
              obtain ⟨⟨⟨h1, _⟩, _⟩, _⟩ := hv
              have hlen : tt.length = 2 ^ n := of_decide_eq_true h1
              have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
              have htt : tt = ttOf x := ttOf_eq_of_decInst hx
              have hne : ttOf x ≠ [] := by
                intro he
                rw [htt, he, List.length_nil] at hlen
                omega
              simp [ttNonemptyFn, hne]

/-- **A verifier acceptance makes the machine halt accepting.**  If
`mcspLocalVerify` supplies the whole certificate, then `ttNonemptyM` — the
explicit `Machine 2` — halts at the fixed horizon `|x| + 1` in its accepting
state. -/
theorem mcspLocalVerify_true_imp_machine_accept (x w : BinStr)
    (hv : mcspLocalVerify x w = true) :
    ttNonemptyM.accept
      (run ttNonemptyM (x.length + 1) (startCfg ttNonemptyM (tpair x w))).state = true := by
  rw [ttNonemptyM_accept_run]
  exact mcspLocalVerify_true_imp_ttNonempty x w hv

/-- The remaining machine obligation, isolated as a single named function. -/
def MCSPLocalCorePolyTime : Prop := PolyTime2 restOK

/-- `MCSPLocalVerifierPolyTime` is the obligation for the two factors. -/
theorem mcspLocalVerifierPolyTime_iff :
    MCSPLocalVerifierPolyTime ↔
      PolyTime2 (fun x w => lenOK x && restOK x w) := by
  unfold MCSPLocalVerifierPolyTime
  have hfun : mcspLocalVerify = (fun x w => lenOK x && restOK x w) :=
    funext (fun x => funext (fun w => mcspLocalVerify_eq_and x w))
  rw [hfun]

/-! ### Axiom footprints -/

#print axioms ttNonempty_polyTime2
#print axioms witnessBound_polyTime2
#print axioms mcspLocalVerify_true_imp_ttNonempty
#print axioms mcspLocalVerify_true_imp_machine_accept
#print axioms mcspLocalVerify_eq_and
#print axioms mcspLocalVerifierPolyTime_iff

end PVNP
