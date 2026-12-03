/-
The instance decoder: staging the unary `n` and `s` of `encInst n s tt`.

`PVNP/MCSP.lean` defines `encInst n s tt = encNat n ++ encNat s ++ tt` with
`encNat k = replicate k true ++ [false]`.  This file builds a `Machine 2` that
reads the instance on tape `0`, stages the two unary numbers on the work tape,
and leaves the instance head at the start of `tt`, in exactly
`n + s + 2 = |encNat n| + |encNat s|` steps.

Work-tape layout at the end: `left = replicate s true ++ false :: replicate n true`
(the head is a blank scratch cell; tape lists are head-first), i.e. a run of `s`
`true`s, the separator `false`, then a run of `n` `true`s.  Tape `1` is never
moved.  `instDecode_layout_decInst` ties the run lengths to `decInst`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateParse`.
-/
import PVNP.GateParse

namespace PVNP

open Tseitin

/-! ## Reading the unary instance -/

/-- Inside `encNat k`, position `t < k` reads `true`. -/
theorem encNat_getElem?_lt (k t : Nat) (h : t < k) : (encNat k)[t]? = some true := by
  have hL : (takeUnary (encNat k)).1 = k := by
    have := takeUnary_encNat k []
    simpa using congrArg Prod.fst this
  exact getElem?_takeUnary_true (encNat k) t (by rw [hL]; exact h)

/-- The terminating `false` of `encNat k`, followed by anything, sits at `k`. -/
theorem encNat_getElem?_self (k : Nat) (rest : BinStr) :
    (encNat k ++ rest)[k]? = some false := by
  induction k generalizing rest with
  | zero => simp [encNat]
  | succ k ih =>
      have hsplit : encNat (k + 1) ++ rest = true :: (encNat k ++ rest) := by
        simp [encNat, List.replicate_succ]
      rw [hsplit, List.getElem?_cons_succ]
      exact ih rest

theorem encInst_true_n (n s t : Nat) (tt : BinStr) (h : t < n) :
    (encInst n s tt)[t]? = some true := by
  unfold encInst
  exact getElem?_takeUnary_true (encNat n ++ (encNat s ++ tt)) t
    (by rw [takeUnary_encNat]; exact h)

theorem encInst_false_n (n s : Nat) (tt : BinStr) :
    (encInst n s tt)[n]? = some false := by
  unfold encInst
  exact encNat_getElem?_self n (encNat s ++ tt)

theorem encInst_true_s (n s j : Nat) (tt : BinStr) (h : j < s) :
    (encInst n s tt)[n + 1 + j]? = some true := by
  unfold encInst
  rw [show n + 1 + j = (encNat n).length + j by simp [encNat, List.length_replicate]]
  rw [List.getElem?_append_right (by omega)]
  rw [show (encNat n).length + j - (encNat n).length = j by omega]
  exact getElem?_takeUnary_true (encNat s ++ tt) j (by rw [takeUnary_encNat]; exact h)

theorem encInst_false_s (n s : Nat) (tt : BinStr) :
    (encInst n s tt)[n + 1 + s]? = some false := by
  unfold encInst
  rw [show n + 1 + s = (encNat n).length + s by simp [encNat, List.length_replicate]]
  rw [List.getElem?_append_right (by omega)]
  rw [show (encNat n).length + s - (encNat n).length = s by omega]
  exact encNat_getElem?_self s tt

/-! ## The decoder machine -/

/-- The direction vector that moves input `0` right and leaves input `1` fixed. -/
def dir0R : Fin 2 → Dir := fun j => if j = 0 then Dir.R else Dir.N

@[simp] theorem dir0R_zero : dir0R 0 = Dir.R := rfl
@[simp] theorem dir0R_one : dir0R 1 = Dir.N := by
  show (if (1 : Fin 2) = 0 then Dir.R else Dir.N) = Dir.N
  rw [if_neg (by decide)]

/-- The transition of the decoder. -/
def instStep (q : Fin 4) (σ : Fin 2 → Option Bool) (_w : Bool) :
    Fin 4 × Bool × Dir × (Fin 2 → Dir) :=
    match q.val with
    | 0 =>
        match σ 0 with
        | some true  => ((0 : Fin 4), true, Dir.R, dir0R)
        | some false => ((1 : Fin 4), false, Dir.R, dir0R)
        | none       => ((3 : Fin 4), false, Dir.N, fun _ => Dir.N)
    | 1 =>
        match σ 0 with
        | some true  => ((1 : Fin 4), true, Dir.R, dir0R)
        | some false => ((2 : Fin 4), false, Dir.N, dir0R)
        | none       => ((3 : Fin 4), false, Dir.N, fun _ => Dir.N)
    | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The decoder: state `0` counts `n`, state `1` counts `s`, states `2`/`3` halt
accepting / rejecting. -/
abbrev instDecodeM : Machine 2 where
  Q      := 4
  start  := (0 : Fin 4)
  isHalt q := decide (q.val = 2 ∨ q.val = 3)
  accept q := decide (q.val = 2)
  step q σ w := instStep q σ w

theorem instDecodeM_absorbing : Absorbing instDecodeM := by
  intro q σ w hq
  have hq' : q.val = 2 ∨ q.val = 3 := by
    have := hq; simp only [instDecodeM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq2 : q = (2 : Fin 4) := Fin.ext h
    subst hq2
    show (instStep (2 : Fin 4) σ w).1 = (2 : Fin 4)
    rfl
  · have hq3 : q = (3 : Fin 4) := Fin.ext h
    subst hq3
    show (instStep (3 : Fin 4) σ w).1 = (3 : Fin 4)
    rfl

/-! ## Phase A: counting `n` -/

/-- After `t ≤ n` steps of the first phase. -/
def InstA (n s : Nat) (tt w : BinStr) (t : Nat) (c : Config 2 instDecodeM) : Prop :=
  c.state = (0 : Fin 4) ∧ c.inputs 0 = ⟨encInst n s tt, t⟩ ∧ c.inputs 1 = ⟨w, 0⟩ ∧
    c.work = ⟨List.replicate t true, false, []⟩

theorem InstA_start (n s : Nat) (tt w : BinStr) :
    InstA n s tt w 0 (startCfg instDecodeM (tpair (encInst n s tt) w)) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [startCfg, tpair]

theorem InstA_step (n s : Nat) (tt w : BinStr) (t : Nat) (c : Config 2 instDecodeM)
    (ht : t < n) (h : InstA n s tt w t c) :
    InstA n s tt w (t + 1) (stepCfg instDecodeM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hx : (encInst n s tt)[t]? = some true := encInst_true_n n s t tt ht
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true := by
    show InTape.read (c.inputs 0) = some true
    rw [hi0]; exact hx
  have hstep : instStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = ((0 : Fin 4), true, Dir.R, dir0R) := by
    rw [hst]; simp [instStep, hr0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (instStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell).1 = (0 : Fin 4)
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((instStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨encInst n s tt, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.R = _
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((instStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
        = ⟨w, 0⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.N = _
    rw [hi1]; rfl
  · show (stepCfg instDecodeM c).work = ⟨List.replicate (t + 1) true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw]
    rfl

theorem InstA_run (n s : Nat) (tt w : BinStr) :
    ∀ t, t ≤ n → InstA n s tt w t (run instDecodeM t (startCfg instDecodeM (tpair (encInst n s tt) w))) := by
  intro t
  induction t with
  | zero => intro _; exact InstA_start n s tt w
  | succ t ih =>
      intro ht
      exact InstA_step n s tt w t _ (by omega) (ih (by omega))

/-- Phase B: counting `s`, after `u ≤ s` steps. -/
def InstB (n s : Nat) (tt w : BinStr) (u : Nat) (c : Config 2 instDecodeM) : Prop :=
  c.state = (1 : Fin 4) ∧ c.inputs 0 = ⟨encInst n s tt, n + 1 + u⟩ ∧ c.inputs 1 = ⟨w, 0⟩ ∧
    c.work = ⟨List.replicate u true ++ false :: List.replicate n true, false, []⟩

/-- End of phase A: write the separator and enter phase B at `u = 0`. -/
theorem InstB_start (n s : Nat) (tt w : BinStr) :
    InstB n s tt w 0 (run instDecodeM (n + 1) (startCfg instDecodeM (tpair (encInst n s tt) w))) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := InstA_run n s tt w n (Nat.le_refl n)
  have hx : (encInst n s tt)[n]? = some false := encInst_false_n n s tt
  have hr0 : (fun i : Fin 2 => InTape.read ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs i)) 0
      = some false := by
    show InTape.read ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 0) = some false
    rw [hi0]; exact hx
  have hstep : instStep (run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).state
      (fun i => InTape.read ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs i))
      (run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).work.cell
      = ((1 : Fin 4), false, Dir.R, dir0R) := by
    rw [hst]; simp [instStep, hr0]
  show InstB n s tt w 0 (stepCfg instDecodeM
    (run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (instStep _ _ _).1 = (1 : Fin 4)
    rw [hstep]
  · show InTape.move ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 0)
        ((instStep _ _ _).2.2.2 0) = ⟨encInst n s tt, n + 1 + 0⟩
    rw [hstep]
    show InTape.move ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 0) Dir.R
      = ⟨encInst n s tt, n + 1 + 0⟩
    rw [hi0]; rfl
  · show InTape.move ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 1)
        ((instStep _ _ _).2.2.2 1) = ⟨w, 0⟩
    rw [hstep]
    show InTape.move ((run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 1) Dir.N = ⟨w, 0⟩
    rw [hi1]; rfl
  · show (stepCfg instDecodeM
        (run instDecodeM n (startCfg instDecodeM (tpair (encInst n s tt) w)))).work
      = ⟨List.replicate 0 true ++ false :: List.replicate n true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw]
    rfl

theorem InstB_step (n s : Nat) (tt w : BinStr) (u : Nat) (c : Config 2 instDecodeM)
    (hu : u < s) (h : InstB n s tt w u c) :
    InstB n s tt w (u + 1) (stepCfg instDecodeM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hx : (encInst n s tt)[n + 1 + u]? = some true := encInst_true_s n s u tt hu
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true := by
    show InTape.read (c.inputs 0) = some true
    rw [hi0]; exact hx
  have hstep : instStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 4), true, Dir.R, dir0R) := by
    rw [hst]; simp [instStep, hr0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (instStep _ _ _).1 = (1 : Fin 4)
    rw [hstep]
  · show InTape.move (c.inputs 0) ((instStep _ _ _).2.2.2 0)
        = ⟨encInst n s tt, n + 1 + (u + 1)⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.R = _
    rw [hi0]
    rfl
  · show InTape.move (c.inputs 1) ((instStep _ _ _).2.2.2 1) = ⟨w, 0⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.N = _
    rw [hi1]; rfl
  · show (stepCfg instDecodeM c).work
      = ⟨List.replicate (u + 1) true ++ false :: List.replicate n true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw]
    simp only [Tape.write, Tape.move, Tape.moveR]
    simp [List.replicate_succ, List.cons_append]

theorem InstB_run (n s : Nat) (tt w : BinStr) :
    ∀ u, u ≤ s → InstB n s tt w u
      (run instDecodeM u (run instDecodeM (n + 1) (startCfg instDecodeM (tpair (encInst n s tt) w)))) := by
  intro u
  induction u with
  | zero => intro _; exact InstB_start n s tt w
  | succ u ih =>
      intro hu
      show InstB n s tt w (u + 1)
        (stepCfg instDecodeM (run instDecodeM u (run instDecodeM (n + 1)
          (startCfg instDecodeM (tpair (encInst n s tt) w)))))
      exact InstB_step n s tt w u _ (by omega) (ih (by omega))

/-- **The instance decoder.**  In `n + s + 2` steps the machine stages the two
unary runs on the work tape, leaves the instance head at the start of `tt`, and
does not touch tape `1`. -/
theorem instDecode_run (n s : Nat) (tt w : BinStr) :
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).state = (2 : Fin 4) ∧
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).work
      = (⟨List.replicate s true ++ false :: List.replicate n true, false, []⟩ : Tape) ∧
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 0
      = ⟨encInst n s tt, n + s + 2⟩ ∧
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 1
      = ⟨w, 0⟩ := by
  obtain ⟨hst, hi0, hi1, hw⟩ := InstB_run n s tt w s (Nat.le_refl s)
  have hx : (encInst n s tt)[n + 1 + s]? = some false := encInst_false_s n s tt
  have hr0 : (fun i : Fin 2 => InTape.read ((run instDecodeM s (run instDecodeM (n + 1)
        (startCfg instDecodeM (tpair (encInst n s tt) w)))).inputs i)) 0 = some false := by
    show InTape.read ((run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w)))).inputs 0) = some false
    rw [hi0]; exact hx
  have hstep : instStep (run instDecodeM s (run instDecodeM (n + 1)
        (startCfg instDecodeM (tpair (encInst n s tt) w)))).state
      (fun i => InTape.read ((run instDecodeM s (run instDecodeM (n + 1)
        (startCfg instDecodeM (tpair (encInst n s tt) w)))).inputs i))
      (run instDecodeM s (run instDecodeM (n + 1)
        (startCfg instDecodeM (tpair (encInst n s tt) w)))).work.cell
      = ((2 : Fin 4), false, Dir.N, dir0R) := by
    rw [hst]; simp [instStep, hr0]
  have htime : n + s + 2 = n + 1 + (s + 1) := by omega
  have hrun : run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))
      = stepCfg instDecodeM (run instDecodeM s (run instDecodeM (n + 1)
          (startCfg instDecodeM (tpair (encInst n s tt) w)))) := by
    rw [htime, run_add]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]
    show (instStep _ _ _).1 = (2 : Fin 4)
    rw [hstep]
  · rw [hrun]
    show (stepCfg instDecodeM (run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w))))).work = _
    simp only [stepCfg]
    rw [hstep, hw]
    rfl
  · rw [hrun]
    show (stepCfg instDecodeM (run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w))))).inputs 0 = _
    simp only [stepCfg]
    rw [hstep]
    show InTape.move ((run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w)))).inputs 0) Dir.R = _
    rw [hi0]
    simp only [InTape.move, InTape.moveR]
    congr 1
    omega
  · rw [hrun]
    show (stepCfg instDecodeM (run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w))))).inputs 1 = _
    simp only [stepCfg]
    rw [hstep]
    show InTape.move ((run instDecodeM s (run instDecodeM (n + 1)
      (startCfg instDecodeM (tpair (encInst n s tt) w)))).inputs 1) Dir.N = _
    rw [hi1]; rfl

/-- **Correspondence to `decInst`.**  The instance decodes to `(n,s,tt)`, and the run's
work tape holds the two unary fields (`s` nearest the head, then `n`), with the input head at
the start of `tt`. -/
theorem instDecode_layout_decInst (n s : Nat) (tt w : BinStr) :
    decInst (encInst n s tt) = some (n, s, tt) ∧
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).work
      = (⟨List.replicate s true ++ false :: List.replicate n true, false, []⟩ : Tape) ∧
    (run instDecodeM (n + s + 2) (startCfg instDecodeM (tpair (encInst n s tt) w))).inputs 0
      = ⟨encInst n s tt, n + s + 2⟩ :=
  ⟨decInst_enc n s tt, (instDecode_run n s tt w).2.1, (instDecode_run n s tt w).2.2.1⟩

/-- The run time is the total encoded length of the two unary numbers. -/
theorem instDecode_time_eq (n s : Nat) :
    n + s + 2 = (encNat n).length + (encNat s).length := by
  simp only [encNat, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-! ### Axiom footprints -/

#print axioms encNat_getElem?_lt
#print axioms encNat_getElem?_self
#print axioms instDecodeM_absorbing
#print axioms InstA_run
#print axioms InstB_run
#print axioms instDecode_run
#print axioms instDecode_time_eq
#print axioms instDecode_layout_decInst

end PVNP
