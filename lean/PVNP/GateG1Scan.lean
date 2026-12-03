/-
Arbitrary-bit token dispatch for `scanTagM`.

`scanTagM` (PVNP/GateTag.lean) is the slot-counter scan that reads circuit
tokens off input tape `1`.  Its per-token and underflow lemmas are stated for a
*staged* input `pre ++ tokBits t ++ suf`: the caller already knows which token
is at the head.  A `G1` validator, by contrast, sees the raw witness bit string
and must decode whatever token happens to be there (rejecting truncated tags).

This file supplies that decoding layer.  `peelUnary` reads a *terminated* unary
index; `peel : BinStr → Option (UCTok × BinStr)` greedily peels the first token
of a bit string, returning `none` exactly on a truncated tag (a bare `true`, a
bare `true true`, or an `inp` whose unary index runs off the end).  Then

* `peel_spec` — `peel bs = some (t, r) → bs = tokBits t ++ r`;
* `scanTagM_peel_step` — from the read state on `pre ++ bs` with a positive
  counter, one token of the *decoded* `t` performs exactly the staged token
  step (return to the read state, head advanced by `tokBits t`, counter
  `p - 1 + tokArity t`);
* `scanTagM_peel_underflow` — from the read state with an empty counter, any
  decoded token reaches the reject state.

These are the per-step facts a full arbitrary-bit verdict iterates; the
iteration, the header phase and the rewind/erase cleanup are the remaining tape
engineering.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateG1`.
-/
import PVNP.GateG1
import PVNP.GateTag

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-! ## Peeling a terminated unary index -/

/-- Read a *terminated* unary number: `true`s up to the first `false`.  Returns
`none` if the run is unterminated. -/
def peelUnary : BinStr → Option (Nat × BinStr)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (peelUnary rest).map (fun p => (p.1 + 1, p.2))

/-- `encNat (i+1) ++ r` is `true` consed onto `encNat i ++ r`. -/
theorem encNat_succ_cons (i : Nat) (r : BinStr) :
    encNat (i + 1) ++ r = true :: (encNat i ++ r) := by
  simp [encNat, List.replicate_succ, List.cons_append]

/-- A peeled unary number reconstructs exactly `encNat i ++ r`. -/
theorem peelUnary_spec : ∀ {bs : BinStr} {i : Nat} {r : BinStr},
    peelUnary bs = some (i, r) → bs = encNat i ++ r := by
  intro bs
  induction bs with
  | nil => intro i r h; simp [peelUnary] at h
  | cons b rest ih =>
      intro i r h
      cases b with
      | false =>
          simp [peelUnary] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [encNat]
      | true =>
          simp only [peelUnary] at h
          cases hp : peelUnary rest with
          | none => rw [hp] at h; simp at h
          | some q =>
              rw [hp] at h
              obtain ⟨i', r'⟩ := q
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hii, hrr⟩ := h
              subst hii
              subst hrr
              rw [ih hp, encNat_succ_cons]

/-! ## Peeling the first token -/

/-- Greedily peel the first token of a bit string.  `none` means the head does
not begin a complete token (a truncated tag or a runaway `inp` index). -/
def peel : BinStr → Option (UCTok × BinStr)
  | [] => none
  | false :: rest => (peelUnary rest).map (fun p => (UCTok.inp p.1, p.2))
  | true :: [] => none
  | true :: false :: rest => some (UCTok.not, rest)
  | true :: true :: [] => none
  | true :: true :: false :: rest => some (UCTok.and, rest)
  | true :: true :: true :: rest => some (UCTok.or, rest)

/-- A peeled token reconstructs its bit pattern followed by the remainder. -/
theorem peel_spec : ∀ {bs : BinStr} {t : UCTok} {r : BinStr},
    peel bs = some (t, r) → bs = tokBits t ++ r := by
  intro bs
  match bs with
  | [] => intro t r h; simp [peel] at h
  | false :: rest =>
      intro t r h
      simp only [peel] at h
      cases hp : peelUnary rest with
      | none => rw [hp] at h; simp at h
      | some q =>
          rw [hp] at h
          obtain ⟨i, r'⟩ := q
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := peelUnary_spec hp
          simp [tokBits, this]
  | true :: [] => intro t r h; simp [peel] at h
  | true :: false :: rest =>
      intro t r h
      simp only [peel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [tokBits]
  | true :: true :: [] => intro t r h; simp [peel] at h
  | true :: true :: false :: rest =>
      intro t r h
      simp only [peel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [tokBits]
  | true :: true :: true :: rest =>
      intro t r h
      simp only [peel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [tokBits]

/-! ## Arbitrary-bit per-token step and underflow -/

/-- **Arbitrary-bit token step.**  From the read state, with the head at the
start of `bs` and a positive counter, one token of the *decoded* first token of
`bs` executes exactly the staged token cycle of `scanTagM_token`. -/
theorem scanTagM_peel_step (bs : BinStr) (t : UCTok) (rest : BinStr)
    (hpeel : peel bs = some (t, rest)) (p : Nat) (hp : 1 ≤ p)
    (pre : BinStr) (c : Config 2 scanTagM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ bs, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM (tagSteps t) c).state = (0 : Fin 17) ∧
    (run scanTagM (tagSteps t) c).inputs 1
      = ⟨(pre ++ tokBits t) ++ rest, (pre ++ tokBits t).length⟩ ∧
    (run scanTagM (tagSteps t) c).work.left
      = List.replicate (p - 1 + tokArity t) true := by
  have hbs : bs = tokBits t ++ rest := peel_spec hpeel
  have hin' : c.inputs 1 = ⟨pre ++ tokBits t ++ rest, pre.length⟩ := by
    rw [hin, hbs]; simp [List.append_assoc]
  have h := scanTagM_token t pre rest p hp c hc hin' hw
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  simp [List.append_assoc, List.length_append]

/-- **Arbitrary-bit underflow.**  From the read state with an empty counter, any
decoded token reaches the reject state. -/
theorem scanTagM_peel_underflow (bs : BinStr) (t : UCTok) (rest : BinStr)
    (hpeel : peel bs = some (t, rest)) (pre : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ bs, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM (tagUnderSteps t) c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM (tagUnderSteps t) c).state = false := by
  have hbs : bs = tokBits t ++ rest := peel_spec hpeel
  have hin' : c.inputs 1 = ⟨pre ++ tokBits t ++ rest, pre.length⟩ := by
    rw [hin, hbs]; simp [List.append_assoc]
  exact scanTagM_underflow_token t pre rest c hc hin' hw

/-! ### Full tokenisation (fuel-indexed) -/

/-- Greedily tokenise with a fuel (one token per unit).  Returns `none` on a
truncated tag. -/
def tokenizeGo : Nat → BinStr → Option (List UCTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, bs =>
      match peel bs with
      | none => none
      | some (t, rest) => (tokenizeGo f rest).map (fun ts => t :: ts)

/-- **Any successful tokenisation reconstructs `encToks`.** -/
theorem tokenizeGo_spec : ∀ (f : Nat) (bs : BinStr) (ts : List UCTok),
    tokenizeGo f bs = some ts → bs = encToks ts := by
  intro f
  induction f with
  | zero => intro bs ts h; simp [tokenizeGo] at h
  | succ f ih =>
      intro bs ts h
      cases bs with
      | nil =>
          simp [tokenizeGo] at h
          obtain rfl := h
          rfl
      | cons b rest =>
          cases hp : peel (b :: rest) with
          | none =>
              have : tokenizeGo (f + 1) (b :: rest) = none := by simp [tokenizeGo, hp]
              rw [this] at h; simp at h
          | some q =>
              obtain ⟨t, r⟩ := q
              have hstep : tokenizeGo (f + 1) (b :: rest)
                  = (tokenizeGo f r).map (fun ts => t :: ts) := by
                simp [tokenizeGo, hp]
              rw [hstep] at h
              cases htq : tokenizeGo f r with
              | none => rw [htq] at h; simp at h
              | some ts' =>
                  rw [htq] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  have hbs := peel_spec hp
                  have hrest := ih r ts' htq
                  rw [hbs, hrest]
                  rfl

/-- Tokenise the whole string with enough fuel (`length + 1`). -/
def tokenize (bs : BinStr) : Option (List UCTok) := tokenizeGo (bs.length + 1) bs

/-- **Any successful tokenisation reconstructs `encToks`.** -/
theorem tokenize_spec {bs : BinStr} {ts : List UCTok}
    (h : tokenize bs = some ts) : bs = encToks ts :=
  tokenizeGo_spec _ bs ts h

/-! ### Verdict over arbitrary bits (accept path) -/

/-- **Arbitrary-bit verdict, tokenisable case.**  If the whole input tokenises
to `ts`, then from the read state on `pre ++ bs` with counter `p`, `scanTagM`
accepts after `tagSum ts + 3` steps exactly when the slot counter ends at `0`
(`runPend ts p = some 0`).  With `p = 1` this is `decide (runToks ts [1] = some
[])` (the strict whole-block validator) by `runPend_one_iff`. -/
theorem scanTagM_tokenize_verdict (bs : BinStr) (ts : List UCTok) (p : Nat)
    (pre : BinStr) (c : Config 2 scanTagM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ bs, pre.length⟩)
    (hw : c.work.left = List.replicate p true)
    (htok : tokenize bs = some ts) :
    scanTagM.accept (run scanTagM (tagSum ts + 3) c).state
      = decide (runPend ts p = some 0) := by
  have hbs : bs = encToks ts := tokenize_spec htok
  have hin' : c.inputs 1 = ⟨pre ++ encToks ts, pre.length⟩ := by rw [hin, hbs]
  rw [scanTagM_verdict_gen ts p pre c hc hin' hw]
  exact machineVerdict_eq ts p

/-- The `p = 1` specialisation: strict whole-block validity. -/
theorem scanTagM_tokenize_verdict_one (bs : BinStr) (ts : List UCTok)
    (pre : BinStr) (c : Config 2 scanTagM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ bs, pre.length⟩)
    (hw : c.work.left = List.replicate 1 true)
    (htok : tokenize bs = some ts) :
    scanTagM.accept (run scanTagM (tagSum ts + 3) c).state
      = decide (runToks ts [1] = some []) := by
  rw [scanTagM_tokenize_verdict bs ts 1 pre c hc hin hw htok]
  by_cases h : runPend ts 1 = some 0
  · have h' : runToks ts [1] = some [] := (runPend_one_iff ts).mp h
    simp [h, h']
  · have h' : ¬ (runToks ts [1] = some []) := fun hh => h ((runPend_one_iff ts).mpr hh)
    simp [h, h']

/-! ### Truncated tags reject -/

/-- The bit at the end of `pre ++ [true]` reads `true`. -/
theorem read_last_true (pre : BinStr) : (pre ++ [true])[pre.length]? = some true := by
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Nothing is read past `pre ++ [true]`. -/
theorem read_last_none (pre : BinStr) : (pre ++ [true])[pre.length + 1]? = none := by
  apply List.getElem?_eq_none
  simp

/-- First bit of `pre ++ [true,true]`. -/
theorem read_two_zero (pre : BinStr) : (pre ++ [true, true])[pre.length]? = some true := by
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Second bit of `pre ++ [true,true]`. -/
theorem read_two_one (pre : BinStr) : (pre ++ [true, true])[pre.length + 1]? = some true := by
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Nothing is read past `pre ++ [true,true]`. -/
theorem read_two_none (pre : BinStr) : (pre ++ [true, true])[pre.length + 2]? = none := by
  apply List.getElem?_eq_none
  simp

/-- **A bare `true` tag truncates: reject.**  From the read state on
`pre ++ [true]` the machine reaches the reject state in two steps. -/
theorem scanTagM_trunc_one (pre : BinStr) (p : Nat) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ [true], pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM 2 c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM 2 c).state = false := by
  have hbit0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hin]; exact read_last_true pre
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hbit0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ [true], pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hbit1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = none := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = none
    rw [hi1]; exact read_last_none pre
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by
    rw [hc1]; simp [tagStep, hbit1]
  have hstate : (run scanTagM 2 c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _
    simp only [stepCfg]; rw [hs2]
  refine ⟨hstate, ?_⟩
  rw [hstate]; rfl

/-- **A bare `true true` tag truncates: reject**, in three steps. -/
theorem scanTagM_trunc_two (pre : BinStr) (p : Nat) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ [true, true], pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM 3 c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM 3 c).state = false := by
  have hbit0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hin]; exact read_two_zero pre
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hbit0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ [true, true], pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hbit1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some true
    rw [hi1]; exact read_two_one pre
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((2 : Fin 17), false, Dir.N, dir1R) := by
    rw [hc1]; simp [tagStep, hbit1]
  have hc2 : (run scanTagM 2 c).state = (2 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ [true, true], pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hbit2 : (fun i => InTape.read ((run scanTagM 2 c).inputs i)) 1 = none := by
    show InTape.read ((run scanTagM 2 c).inputs 1) = none
    rw [hi2]; exact read_two_none pre
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2]; simp [tagStep, hbit2]
  have hstate : (run scanTagM 3 c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _
    simp only [stepCfg]; rw [hs3]
  refine ⟨hstate, ?_⟩
  rw [hstate]; rfl

/-! ### Axiom footprints -/

#print axioms tokenizeGo_spec
#print axioms tokenize_spec
#print axioms scanTagM_tokenize_verdict
#print axioms scanTagM_tokenize_verdict_one
#print axioms encNat_succ_cons
#print axioms peelUnary_spec
#print axioms peel_spec
#print axioms scanTagM_peel_step
#print axioms scanTagM_peel_underflow
#print axioms read_last_true
#print axioms read_two_one
#print axioms scanTagM_trunc_one
#print axioms scanTagM_trunc_two

end PVNP
