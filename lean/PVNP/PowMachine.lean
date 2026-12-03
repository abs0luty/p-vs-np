/-
An explicit two-tape machine computing `2 ^ n` in unary.

Input tape `0` and input tape `1` both carry `List.replicate n true`.  The
machine writes `2 ^ n` `true`s to its single work tape and halts.  This proves
`PowExists` (the meaningful form of the power obligation; `PowBoundExists` from
`PVNP.LocalMulMachine` only asserts halting and is recorded as vacuous below).

Design summary
--------------
Both input tapes are read-only in this model, so the only writable store is the
single work tape.  The value is kept as a unary run in `work.left`, head just
east of it.  The outer loop reads one symbol of tape `0` per round; each round
doubles the run, so after `i` rounds the run has length `2 ^ i`.

In-place doubling uses one blank "marker" cell separating the already-doubled
*output* (west, in `left`) from the *remaining* unread trues (east, in `right`).
One round:

* the marker probes its east neighbour; a `true` (remaining symbol) is consumed
  as one unit, a `false` ends the doubling (all remaining symbols consumed);
* each consumed unit floats west across the output (restoring every `true`
  behind the head) and one fresh `true` is emitted at the far west end.

So each consumed unit adds two trues to the output (one transferred, one
emitted), and the run length doubles.  A "prep" pass drags the head back west of
the doubled run between rounds; the very last round halts with the head just
east of the run, so `work.left` is exactly the unary value.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.MulVariable`.
-/
import PVNP.MulVariable

namespace PVNP

open Tseitin

set_option maxHeartbeats 4000000

/-! ## The state set -/

def pwQ : Nat := 11

def pwINIT : Fin pwQ := ⟨0, by decide⟩
def pwBND  : Fin pwQ := ⟨1, by decide⟩
def pwM    : Fin pwQ := ⟨2, by decide⟩
def pwCHK  : Fin pwQ := ⟨3, by decide⟩
def pwFIX  : Fin pwQ := ⟨4, by decide⟩
def pwEMIT : Fin pwQ := ⟨5, by decide⟩
def pwWEST : Fin pwQ := ⟨6, by decide⟩
def pwEAST : Fin pwQ := ⟨7, by decide⟩
def pwPRE  : Fin pwQ := ⟨8, by decide⟩
def pwPRE1 : Fin pwQ := ⟨9, by decide⟩
def pwHALT : Fin pwQ := ⟨10, by decide⟩

/-- The transition function.  Only tape `0` is read and moved; tape `1` is never
touched. -/
def powStep (q : Fin pwQ) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin pwQ × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 => (pwBND, true, Dir.R, fun _ => Dir.N)
  | 1 =>
      match σ 0 with
      | some _ => (pwPRE, w, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
      | none   => (pwHALT, w, Dir.N, fun _ => Dir.N)
  | 2 => (pwCHK, w, Dir.R, fun _ => Dir.N)
  | 3 =>
      if w then (pwFIX, false, Dir.L, fun _ => Dir.N)
      else (pwBND, w, Dir.L, fun _ => Dir.N)
  | 4 => (pwEMIT, true, Dir.R, fun _ => Dir.N)
  | 5 => (pwWEST, w, Dir.L, fun _ => Dir.N)
  | 6 =>
      if w then (pwWEST, w, Dir.L, fun _ => Dir.N)
      else (pwEAST, true, Dir.R, fun _ => Dir.N)
  | 7 =>
      if w then (pwEAST, w, Dir.R, fun _ => Dir.N)
      else (pwM, w, Dir.N, fun _ => Dir.N)
  | 8 => (pwPRE1, w, Dir.L, fun _ => Dir.N)
  | 9 =>
      if w then (pwPRE1, w, Dir.L, fun _ => Dir.N)
      else (pwM, w, Dir.N, fun _ => Dir.N)
  | _ => (pwHALT, w, Dir.N, fun _ => Dir.N)

/-- The unary power machine. -/
def powVM : Machine 2 where
  Q      := pwQ
  start  := pwINIT
  isHalt q := decide (q.val = 10)
  accept q := decide (q.val = 10)
  step q σ w := powStep q σ w

theorem powVM_halt_true : powVM.isHalt pwHALT = true := rfl

/-! ## A reachability relation (existential step count) -/

/-- `Reach M c c'`: some number of steps takes `c` to `c'`. -/
def Reach {k : Nat} (M : Machine k) (c c' : Config k M) : Prop := ∃ t, run M t c = c'

/-- Splitting a run: `run (a+b) c = run b (run a c)`. -/
theorem pow_run_add {k : Nat} (M : Machine k) (a b : Nat) (c : Config k M) :
    run M (a + b) c = run M b (run M a c) := by
  induction b generalizing c with
  | zero => simp [run]
  | succ b ih =>
      rw [Nat.add_succ]
      show stepCfg M (run M (a + b) c) = run M (b + 1) (run M a c)
      rw [ih c]
      rfl

theorem run_one {k : Nat} (M : Machine k) (c : Config k M) :
    run M 1 c = stepCfg M c := rfl

namespace Reach

theorem refl {k : Nat} (M : Machine k) (c : Config k M) : Reach M c c := ⟨0, rfl⟩

theorem step {k : Nat} {M : Machine k} {c c' : Config k M}
    (h : stepCfg M c = c') : Reach M c c' := ⟨1, by rw [run_one]; exact h⟩

theorem trans {k : Nat} {M : Machine k} {c c' c'' : Config k M}
    (h1 : Reach M c c') (h2 : Reach M c' c'') : Reach M c c'' := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [pow_run_add M a b c, ha, hb]⟩

end Reach

/-! ## The uniform configuration constructor -/

/-- `PC n st p wl wc wr` fixes tape `0` at `⟨replicate n true, p⟩`, tape `1` at
`⟨replicate n true, 0⟩`, and the work tape at `⟨wl, wc, wr⟩`. -/
def PC (n : Nat) (st : Fin pwQ) (p : Nat) (wl : List Bool) (wc : Bool)
    (wr : List Bool) : Config 2 powVM :=
  { state := st
    inputs := fun j => if j = 0 then (⟨List.replicate n true, p⟩ : InTape)
                                 else ⟨List.replicate n true, 0⟩
    work := ⟨wl, wc, wr⟩ }

theorem PC_congr {n n' : Nat} {st st' : Fin pwQ} {p p' : Nat}
    {wl wl' : List Bool} {wc wc' : Bool} {wr wr' : List Bool}
    (hn : n = n') (hs : st = st') (hp : p = p')
    (hwl : wl = wl') (hwc : wc = wc') (hwr : wr = wr') :
    PC n st p wl wc wr = PC n' st' p' wl' wc' wr' := by
  subst hn; subst hs; subst hp; subst hwl; subst hwc; subst hwr; rfl

theorem startCfg_PC (n : Nat) :
    startCfg powVM (tpair (List.replicate n true) (List.replicate n true))
      = PC n pwINIT 0 [] false [] := by
  unfold startCfg PC powVM
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = 0
  · subst hj; simp [tpair, Tape.blank]
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp [tpair, Tape.blank]

/-! ## List arithmetic helpers -/

theorem pw_tail_rep (V : Nat) (hV : 1 ≤ V) :
    (List.replicate V true).tail = List.replicate (V - 1) true := by
  cases V with
  | zero => omega
  | succ V => rw [show V + 1 - 1 = V by omega, List.replicate_succ]; rfl

theorem pw_headD_rep (V : Nat) (hV : 1 ≤ V) :
    (List.replicate V true).headD false = true := by
  cases V with
  | zero => omega
  | succ V => rw [List.replicate_succ]; rfl

theorem pw_tail_rep_succ (k : Nat) :
    (List.replicate (k + 1) true).tail = List.replicate k true := by
  rw [List.replicate_succ]; rfl

theorem pw_headD_rep_succ (k : Nat) :
    (List.replicate (k + 1) true).headD false = true := by
  rw [List.replicate_succ]; rfl

theorem pw_tail_rep_app (r : Nat) (F : List Bool) (hr : 1 ≤ r) :
    (List.replicate r true ++ F).tail = List.replicate (r - 1) true ++ F := by
  cases r with
  | zero => omega
  | succ r => rw [show r + 1 - 1 = r by omega, List.replicate_succ, List.cons_append]; rfl

theorem pw_headD_rep_app (r : Nat) (F : List Bool) (hr : 1 ≤ r) :
    (List.replicate r true ++ F).headD false = true := by
  cases r with
  | zero => omega
  | succ r => rw [List.replicate_succ, List.cons_append]; rfl

theorem pw_app_rep_zero (F : List Bool) : List.replicate 0 true ++ F = F := by simp

theorem pw_cons_rep_pred (k : Nat) (hk : 1 ≤ k) (E : List Bool) :
    true :: (List.replicate (k - 1) true ++ E) = List.replicate k true ++ E := by
  cases k with
  | zero => omega
  | succ k => rw [show k + 1 - 1 = k by omega, List.replicate_succ, List.cons_append]

theorem pw_pow2_one_le (i : Nat) : 1 ≤ 2 ^ i := by
  have h : 0 < (2 : Nat) ^ i := Nat.pow_pos (by decide)
  omega

/-! ## Single deterministic steps -/

theorem stepCfg_INIT (n p wl wc wr) :
    stepCfg powVM (PC n pwINIT p wl wc wr)
      = PC n pwBND p (true :: wl) (wr.headD false) (wr.tail) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwINIT, pwBND, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, InTape.moveR]

theorem stepCfg_PRE (n p wl wc wr) :
    stepCfg powVM (PC n pwPRE p wl wc wr)
      = PC n pwPRE1 p wl.tail (wl.headD false) (wc :: wr) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwPRE, pwPRE1, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move]

theorem stepCfg_PRE1_true (n p wl wr) :
    stepCfg powVM (PC n pwPRE1 p wl true wr)
      = PC n pwPRE1 p wl.tail (wl.headD false) (true :: wr) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwPRE1, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte]

theorem stepCfg_PRE1_false (n p wl wr) :
    stepCfg powVM (PC n pwPRE1 p wl false wr) = PC n pwM p wl false wr := by
  unfold PC stepCfg powVM
  simp [powStep, pwPRE1, pwM, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte, Bool.false_eq_true]

theorem stepCfg_M (n p wl wc wr) :
    stepCfg powVM (PC n pwM p wl wc wr)
      = PC n pwCHK p (wc :: wl) (wr.headD false) (wr.tail) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwM, pwCHK, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move]

theorem stepCfg_CHK_true (n p wl wr) :
    stepCfg powVM (PC n pwCHK p wl true wr)
      = PC n pwFIX p wl.tail (wl.headD false) (false :: wr) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwCHK, pwFIX, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte]

theorem stepCfg_CHK_false (n p wl wr) :
    stepCfg powVM (PC n pwCHK p wl false wr)
      = PC n pwBND p wl.tail (wl.headD false) (false :: wr) := by
  unfold PC stepCfg powVM
  simp [powStep, pwCHK, pwBND, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte, Bool.false_eq_true]

theorem stepCfg_FIX (n p wl wc wr) :
    stepCfg powVM (PC n pwFIX p wl wc wr)
      = PC n pwEMIT p (true :: wl) (wr.headD false) (wr.tail) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwFIX, pwEMIT, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move]

theorem stepCfg_EMIT (n p wl wc wr) :
    stepCfg powVM (PC n pwEMIT p wl wc wr)
      = PC n pwWEST p wl.tail (wl.headD false) (wc :: wr) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwEMIT, pwWEST, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move]

theorem stepCfg_WEST_true (n p wl wr) :
    stepCfg powVM (PC n pwWEST p wl true wr)
      = PC n pwWEST p wl.tail (wl.headD false) (true :: wr) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwWEST, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte]

theorem stepCfg_WEST_false (n p wl wr) :
    stepCfg powVM (PC n pwWEST p wl false wr)
      = PC n pwEAST p (true :: wl) (wr.headD false) (wr.tail) := by
  unfold PC stepCfg powVM
  simp [powStep, pwWEST, pwEAST, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte, Bool.false_eq_true]

theorem stepCfg_EAST_true (n p wl wr) :
    stepCfg powVM (PC n pwEAST p wl true wr)
      = PC n pwEAST p (true :: wl) (wr.headD false) (wr.tail) := by
  unfold PC stepCfg powVM
  simp only [powStep, pwEAST, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte]

theorem stepCfg_EAST_false (n p wl wr) :
    stepCfg powVM (PC n pwEAST p wl false wr) = PC n pwM p wl false wr := by
  unfold PC stepCfg powVM
  simp [powStep, pwEAST, pwM, Fin.val_mk, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, reduceIte, Bool.false_eq_true]

theorem stepCfg_BND_some (n p wl wc wr) (b : Bool)
    (h : (List.replicate n true)[p]? = some b) :
    stepCfg powVM (PC n pwBND p wl wc wr) = PC n pwPRE (p + 1) wl wc wr := by
  unfold PC stepCfg powVM
  simp only [powStep, pwBND, pwPRE, Fin.val_mk, InTape.read, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, InTape.moveR, h, reduceIte]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = 0
  · subst hj; simp [InTape.move, InTape.moveR, reduceIte]
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp [InTape.move, reduceIte]

theorem stepCfg_BND_none (n p wl wc wr)
    (h : (List.replicate n true)[p]? = none) :
    stepCfg powVM (PC n pwBND p wl wc wr) = PC n pwHALT p wl wc wr := by
  unfold PC stepCfg powVM
  simp only [powStep, pwBND, pwHALT, Fin.val_mk, InTape.read, Tape.write, Tape.move,
    Tape.moveR, Tape.moveL, InTape.move, h, reduceIte]

/-! ## Phase lemmas -/

/-- Prep inner: west-walk over `a` trues, leaving `b` more, with `a + b + 1 = V`. -/
theorem pre1_aux (n p V : Nat) (vR : List Bool) :
    ∀ a b, a + b + 1 = V →
      Reach powVM
        (PC n pwPRE1 p (List.replicate a true) true
          (List.replicate b true ++ false :: vR))
        (PC n pwM p [] false (List.replicate V true ++ false :: vR)) := by
  intro a
  induction a with
  | zero =>
      intro b hb
      refine Reach.trans
        (c' := PC n pwPRE1 p [] false (true :: (List.replicate b true ++ false :: vR)))
        (Reach.step ?_) (Reach.step ?_)
      · rw [stepCfg_PRE1_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · rw [stepCfg_PRE1_false]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [show V = b + 1 by omega, List.replicate_succ, List.cons_append]
  | succ a ih =>
      intro b hb
      refine Reach.trans (Reach.step ?_) (ih (b + 1) (by omega))
      · rw [stepCfg_PRE1_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · exact pw_tail_rep_succ a
        · exact pw_headD_rep_succ a
        · rw [List.replicate_succ, List.cons_append]

/-- Prep phase: from the run on `left` (head east), reach the marker (head west),
run in `right` and one extra trailing false. -/
theorem prep_reach (n p V : Nat) (vR : List Bool) (hV : 1 ≤ V) :
    Reach powVM (PC n pwPRE p (List.replicate V true) false vR)
      (PC n pwM p [] false (List.replicate V true ++ false :: vR)) := by
  refine Reach.trans
    (c' := PC n pwPRE1 p (List.replicate (V - 1) true) true (false :: vR))
    (Reach.step ?_) ?_
  · rw [stepCfg_PRE]
    apply PC_congr
    · rfl
    · rfl
    · rfl
    · exact pw_tail_rep V hV
    · exact pw_headD_rep V hV
    · rfl
  · have h := pre1_aux n p V vR (V - 1) 0 (by omega)
    simpa [pw_app_rep_zero] using h

/-- West travel across the output: from `rep a true` on `left` going down to the
far west, then write `true` and reach `dEast`. -/
theorem pw_west_aux (n p o : Nat) (E : List Bool) :
    ∀ a, a ≤ o →
      Reach powVM
        (PC n pwWEST p (List.replicate a true) true (List.replicate (o - a) true ++ E))
        (PC n pwEAST p (List.replicate 1 true) true (List.replicate o true ++ E)) := by
  intro a
  induction a with
  | zero =>
      intro _
      refine Reach.trans (c' := PC n pwWEST p [] false (List.replicate (o + 1) true ++ E))
        (Reach.step ?_) (Reach.step ?_)
      · rw [stepCfg_WEST_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact pw_cons_rep_pred (o + 1) (by omega) E
      · rw [stepCfg_WEST_false]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · rfl
        · exact pw_headD_rep_app (o + 1) E (by omega)
        · exact pw_tail_rep_app (o + 1) E (by omega)
  | succ a ih =>
      intro ha
      have ha' : a ≤ o := by omega
      refine Reach.trans (Reach.step ?_) (ih ha')
      · rw [stepCfg_WEST_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · exact pw_tail_rep_succ a
        · exact pw_headD_rep_succ a
        · rw [show o - (a + 1) = (o - a) - 1 by omega]
          exact pw_cons_rep_pred (o - a) (by omega) E

/-- East travel back across the output to the marker: from `rep 1 true` on the
left and `rep o true ++ E` on the right, cross the output and stop on the marker
(the first `false`, i.e. `E`). -/
theorem pw_east_aux (n p o : Nat) (E : List Bool) (hE : E.headD false = false) :
    ∀ d, d ≤ o →
      Reach powVM
        (PC n pwEAST p (List.replicate (o + 1 - d) true) true (List.replicate d true ++ E))
        (PC n pwM p (List.replicate (o + 2) true) false E.tail) := by
  intro d
  induction d with
  | zero =>
      intro _
      refine Reach.trans (c' := PC n pwEAST p (List.replicate (o + 2) true) false E.tail)
        (Reach.step ?_) (Reach.step ?_)
      · rw [stepCfg_EAST_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · simpa using pw_cons_rep_pred (o + 2) (by omega) []
        · rw [pw_app_rep_zero]; exact hE
        · rw [pw_app_rep_zero]
      · rw [stepCfg_EAST_false]
  | succ d ih =>
      intro hd
      have hd' : d ≤ o := by omega
      refine Reach.trans (Reach.step ?_) (ih hd')
      · rw [stepCfg_EAST_true]
        apply PC_congr
        · rfl
        · rfl
        · rfl
        · simpa [show o + 1 - (d + 1) = (o + 1 - d) - 1 by omega]
            using pw_cons_rep_pred (o + 1 - d) (by omega) []
        · exact pw_headD_rep_app (d + 1) E (by omega)
        · exact pw_tail_rep_app (d + 1) E (by omega)

/-- One doubling round: from output `o` and `r + 1` remaining to output `o + 2`
and `r` remaining. -/
theorem iter_reach (n p o r : Nat) (F : List Bool) :
    Reach powVM
      (PC n pwM p (List.replicate o true) false (List.replicate (r + 1) true ++ F))
      (PC n pwM p (List.replicate (o + 2) true) false (List.replicate r true ++ F)) := by
  have s1 : Reach powVM
      (PC n pwM p (List.replicate o true) false (List.replicate (r + 1) true ++ F))
      (PC n pwCHK p (false :: List.replicate o true) true
        (List.replicate r true ++ F)) := by
    apply Reach.step
    rw [stepCfg_M]
    apply PC_congr
    · rfl
    · rfl
    · rfl
    · rfl
    · exact pw_headD_rep_app (r + 1) F (by omega)
    · exact pw_tail_rep_app (r + 1) F (by omega)
  have s2 : Reach powVM
      (PC n pwCHK p (false :: List.replicate o true) true (List.replicate r true ++ F))
      (PC n pwFIX p (List.replicate o true) false
        (false :: (List.replicate r true ++ F))) :=
    Reach.step (by rw [stepCfg_CHK_true]; rfl)
  have s3 : Reach powVM
      (PC n pwFIX p (List.replicate o true) false (false :: (List.replicate r true ++ F)))
      (PC n pwEMIT p (List.replicate (o + 1) true) false (List.replicate r true ++ F)) := by
    apply Reach.step
    rw [stepCfg_FIX]
    apply PC_congr
    · rfl
    · rfl
    · rfl
    · simpa using pw_cons_rep_pred (o + 1) (by omega) []
    · rfl
    · rfl
  have s4 : Reach powVM
      (PC n pwEMIT p (List.replicate (o + 1) true) false (List.replicate r true ++ F))
      (PC n pwWEST p (List.replicate o true) true (false :: (List.replicate r true ++ F))) := by
    apply Reach.step
    rw [stepCfg_EMIT]
    apply PC_congr
    · rfl
    · rfl
    · rfl
    · exact pw_tail_rep_succ o
    · exact pw_headD_rep_succ o
    · rfl
  have s5 : Reach powVM
      (PC n pwWEST p (List.replicate o true) true (false :: (List.replicate r true ++ F)))
      (PC n pwEAST p (List.replicate 1 true) true
        (List.replicate o true ++ false :: (List.replicate r true ++ F))) := by
    have h := pw_west_aux n p o (false :: (List.replicate r true ++ F)) o (Nat.le_refl o)
    simpa using h
  have s6 : Reach powVM
      (PC n pwEAST p (List.replicate 1 true) true
        (List.replicate o true ++ false :: (List.replicate r true ++ F)))
      (PC n pwM p (List.replicate (o + 2) true) false (List.replicate r true ++ F)) := by
    have h := pw_east_aux n p o (false :: (List.replicate r true ++ F)) rfl o (Nat.le_refl o)
    simpa using h
  exact Reach.trans s1 (Reach.trans s2 (Reach.trans s3 (Reach.trans s4 (Reach.trans s5 s6))))

/-- Doubling loop: from output `o` and `r` remaining to output `o + 2r` and none. -/
theorem loop_reach (n p : Nat) (F : List Bool) :
    ∀ r o,
      Reach powVM
        (PC n pwM p (List.replicate o true) false (List.replicate r true ++ F))
        (PC n pwM p (List.replicate (o + 2 * r) true) false F) := by
  intro r
  induction r with
  | zero =>
      intro o
      exact Reach.refl powVM _
  | succ r ih =>
      intro o
      refine Reach.trans (iter_reach n p o r F) ?_
      obtain ⟨t, ht⟩ := ih (o + 2)
      exact ⟨t, by simpa [show (o + 2) + 2 * r = o + 2 * (r + 1) by omega] using ht⟩

/-- Terminal step: at the marker with no remaining trues, probe `false` and reach
the boundary with the doubled run on `left`. -/
theorem terminal_reach (n p o : Nat) (rest : List Bool) :
    Reach powVM
      (PC n pwM p (List.replicate o true) false (false :: rest))
      (PC n pwBND p (List.replicate o true) false (false :: rest)) := by
  refine Reach.trans (c' := PC n pwCHK p (false :: List.replicate o true) false rest)
    (Reach.step ?_) (Reach.step ?_)
  · rw [stepCfg_M]; rfl
  · rw [stepCfg_CHK_false]; rfl

/-! ## Boundary configurations and the outer loop -/

/-- Boundary after `i` doublings: run `2^i` in `left`, head east, tape-0 head at
`i`. -/
def PBnd (n i : Nat) : Config 2 powVM :=
  PC n pwBND i (List.replicate (2 ^ i) true) false (List.replicate i false)

/-- Boundary increment: one outer round doubles the run. -/
theorem double_reach (n i : Nat) (hi : i < n) : Reach powVM (PBnd n i) (PBnd n (i + 1)) := by
  have hs1 : Reach powVM (PBnd n i)
      (PC n pwPRE (i + 1) (List.replicate (2 ^ i) true) false (List.replicate i false)) := by
    unfold PBnd
    exact Reach.step (stepCfg_BND_some n i (List.replicate (2 ^ i) true) false
      (List.replicate i false) true (by rw [List.getElem?_replicate]; simp [hi]))
  have hs2 : Reach powVM
      (PC n pwPRE (i + 1) (List.replicate (2 ^ i) true) false (List.replicate i false))
      (PC n pwM (i + 1) [] false
        (List.replicate (2 ^ i) true ++ false :: List.replicate i false)) :=
    prep_reach n (i + 1) (2 ^ i) (List.replicate i false) (pw_pow2_one_le i)
  have hs3 : Reach powVM
      (PC n pwM (i + 1) [] false
        (List.replicate (2 ^ i) true ++ false :: List.replicate i false))
      (PC n pwM (i + 1) (List.replicate (0 + 2 * 2 ^ i) true) false
        (false :: List.replicate i false)) := by
    have h := loop_reach n (i + 1) (false :: List.replicate i false) (2 ^ i) 0
    simpa using h
  have hs4 : Reach powVM
      (PC n pwM (i + 1) (List.replicate (0 + 2 * 2 ^ i) true) false
        (false :: List.replicate i false))
      (PC n pwBND (i + 1) (List.replicate (2 * 2 ^ i) true) false
        (false :: List.replicate i false)) := by
    have h := terminal_reach n (i + 1) (2 * 2 ^ i) (List.replicate i false)
    simpa using h
  have heq : PC n pwBND (i + 1) (List.replicate (2 * 2 ^ i) true) false
        (false :: List.replicate i false) = PBnd n (i + 1) := by
    unfold PBnd
    apply PC_congr
    · rfl
    · rfl
    · rfl
    · rw [show 2 * 2 ^ i = 2 ^ (i + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    · rfl
    · rw [List.replicate_succ]
  obtain ⟨t, ht⟩ := Reach.trans hs3 hs4
  refine Reach.trans hs1 (Reach.trans hs2 ⟨t, ?_⟩)
  rw [ht]
  exact heq

/-- After `i ≤ n` rounds, the run has length `2^i`. -/
theorem outer_reach (n : Nat) :
    ∀ i, i ≤ n → Reach powVM (PBnd n 0) (PBnd n i) := by
  intro i
  induction i with
  | zero => intro _; exact Reach.refl _ _
  | succ i ih =>
      intro hi
      exact Reach.trans (ih (by omega)) (double_reach n i (by omega))

/-- Final halt: reading past the end of tape `0`. -/
theorem bnd_none_reach (n : Nat) :
    Reach powVM (PBnd n n)
      (PC n pwHALT n (List.replicate (2 ^ n) true) false (List.replicate n false)) := by
  unfold PBnd
  exact Reach.step (stepCfg_BND_none n n (List.replicate (2 ^ n) true) false
    (List.replicate n false) (by rw [List.getElem?_replicate]; simp))

/-- The whole machine: from the start configuration to the halting configuration
with `2^n` trues in `work.left`. -/
theorem pow_halt_reach (n : Nat) :
    Reach powVM (startCfg powVM (tpair (List.replicate n true) (List.replicate n true)))
      (PC n pwHALT n (List.replicate (2 ^ n) true) false (List.replicate n false)) := by
  have h0 : Reach powVM (PC n pwINIT 0 [] false []) (PBnd n 0) := by
    apply Reach.step
    rw [stepCfg_INIT]
    unfold PBnd
    simp
  have hmid : Reach powVM (PC n pwINIT 0 [] false []) (PBnd n n) :=
    Reach.trans h0 (outer_reach n n (Nat.le_refl n))
  have hall := Reach.trans hmid (bnd_none_reach n)
  rw [← startCfg_PC n] at hall
  exact hall

/-! ## The power theorems -/

/-- The meaningful power obligation: an explicit `Machine 2` that, on two unary
inputs of length `n`, halts with exactly `2^n` cells in `work.left`. -/
def PowExists : Prop :=
  ∃ M : Machine 2, ∀ n : Nat, ∃ t,
    M.isHalt (run M t (startCfg M (tpair (List.replicate n true) (List.replicate n true)))).state = true ∧
    (run M t (startCfg M (tpair (List.replicate n true) (List.replicate n true)))).work.left.length = 2 ^ n

theorem powVM_spec (n : Nat) :
    ∃ t, powVM.isHalt
        (run powVM t (startCfg powVM (tpair (List.replicate n true) (List.replicate n true)))).state = true ∧
      (run powVM t (startCfg powVM (tpair (List.replicate n true) (List.replicate n true)))).work.left.length
        = 2 ^ n := by
  obtain ⟨t, ht⟩ := pow_halt_reach n
  refine ⟨t, ?_, ?_⟩
  · rw [ht]; exact powVM_halt_true
  · rw [ht]; exact List.length_replicate

/-- **The power machine exists.** -/
theorem PowExists_proof : PowExists :=
  ⟨powVM, fun n => powVM_spec n⟩

/-! ### The vacuity of `PowBoundExists`

`PowBoundExists` only asks for *halting*, which any machine that halts on every
input satisfies; it carries no value obligation.  We record this plainly so the
repository does not mistake it for the real power statement. -/

/-- A machine that halts in one step on every input. -/
def oneHaltM : Machine 2 where
  Q      := 2
  start  := ⟨0, by decide⟩
  isHalt q := decide (q.val = 1)
  accept _ := true
  step _ _ w := (⟨1, by decide⟩, w, Dir.N, fun _ => Dir.N)

theorem oneHaltM_spec (a n : Nat) :
    oneHaltM.isHalt
        (run oneHaltM 1 (startCfg oneHaltM (tpair (List.replicate a true) (List.replicate n true)))).state
      = true := by
  rw [run_one]
  unfold stepCfg oneHaltM
  rfl

/-- `PowBoundExists` holds vacuously: `oneHaltM` halts in one step on every
input.  This is *not* the power obligation; use `PowExists` for that. -/
theorem PowBoundExists_trivial : PowBoundExists :=
  ⟨oneHaltM, fun a n => ⟨1, oneHaltM_spec a n⟩⟩

/-! ### Axiom footprints -/

#print axioms powVM_spec
#print axioms PowExists_proof
#print axioms PowBoundExists_trivial
#print axioms prep_reach
#print axioms pw_west_aux
#print axioms pw_east_aux
#print axioms iter_reach
#print axioms loop_reach
#print axioms double_reach
#print axioms outer_reach

end PVNP
