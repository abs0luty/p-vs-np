/-
The `G3` (input-index) phase, stated guard-relatively.

`PVNP/GateDecomp.lean` splits the gate verdict as
`restOKGateFn = (G1 && G2) && G3`: the structural parse `G1`, the gate-budget
check `G2`, and the input-index check `G3 x w = inputsLt n C`.  `G2` was already
relaxed to a guard-relative obligation (`GateBudgetPhaseClean`, guarded by `G1`)
in `PVNP/GateBudgetPhase.lean`.  This file does the same for `G3`.

Why the relaxation is sound
---------------------------
On a malformed witness `G1 = false`, so the whole conjunction `(G1 && G2) && G3`
is already `false`; the `G3` stage's verdict is then never consumed.  Hence it is
enough for the `G3` machine to halt cleanly on *every* input and to decide `G3`
only when `G1` holds.  That is the predicate

  `G3PhaseClean M  :=  CleanRunWhen M len2 (fun a => G1 (a 0) (a 1))
                                          (fun a => G3 (a 0) (a 1))`.

The guard flow through the pipeline
-----------------------------------
The last stage of `seqM (seqM M1 M2) M3` is entered behind *two* verdicts: the
`G1` verdict of `M1` and the `G2` verdict of `M2`.  `CleanRun.comp_cond` turns
the first two stages into a genuine `CleanRun` of `G1 && G2`
(`CleanRun.comp_cond h1 h2`), and the `G3` stage is then guard-relaxed from `G1`
to `G1 && G2` by monotonicity of the guard (`Bool.and_eq_true`: `G1 && G2 = true`
implies `G1 = true`).  One more `CleanRun.comp_cond` folds the guarded `G3` in,
and `gate_decomp` rewrites the resulting `(G1 && G2) && G3` to `restOKGateFn`.

The exact composition used is therefore

  `M1` (`CleanRun G1`)  --comp_cond-->  `M1;M2` (`CleanRun G1 && G2`)
  `M3` (`CleanRunWhen` under `G1`, guard-relaxed to `G1 && G2`)
  --comp_cond-->  `(M1;M2);M3` (`CleanRun (G1 && G2) && G3`).

Nothing about the *implementation* of the `G3` machine is assumed beyond
`G3PhaseClean`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateBudgetPhase`
(bringing `G1`, `G2`, `G3`, `gate_decomp`, `len2`, `GateBudgetPhaseClean`,
`G1_spec`) and `PVNP.CleanRunWhen`.
-/
import PVNP.GateBudgetPhase
import PVNP.CleanRunWhen
import PVNP.GateTag

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-! ### The guard-relative `G3` interface -/

/-- **The `G3` phase obligation.**  A machine that halts cleanly within the
polynomial bound on every input and decides the input-index check `G3` whenever
the structural parse `G1` has succeeded.  On malformed witnesses the verdict is
unconstrained: the sequencer only consumes it behind an `&&` whose left factor
is already `false`. -/
def G3PhaseClean (M : Machine 2) : Prop :=
  CleanRunWhen M len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1))
    (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))

/-- An unconditional clean run of `G3` is a `G3` phase in particular: the guard
only relaxes the obligation. -/
theorem G3PhaseClean_of_cleanRun {M : Machine 2}
    (h : CleanRun M len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    G3PhaseClean M :=
  CleanRun.toCleanRunWhen h

/-- **Relaxing the `G3` guard from `G1` to `G1 && G2`.**  In the pipeline the
last stage is entered only after `M1` has accepted (`G1`) *and* `M2` has accepted
(`G2`); the sequencer's control makes the `M3` block run regardless, but only the
accepting copy can accept, and that copy corresponds to `G1 && G2 = true`.  Since
`G1 && G2 = true` forces `G1 = true`, the `G1`-guarded correctness hypothesis
applies. -/
theorem G3PhaseClean.guard_and {M : Machine 2} (h : G3PhaseClean M) :
    CleanRunWhen M len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1))
      (fun a : Fin 2 → BinStr => G3 (a 0) (a 1)) :=
  CleanRunWhen.guard_mono h (fun a ha => by
    have hsplit : G1 (a 0) (a 1) = true ∧ G2 (a 0) (a 1) = true :=
      (Bool.and_eq_true (G1 (a 0) (a 1)) (G2 (a 0) (a 1))).mp ha
    exact hsplit.1)

/-! ### Assembly -/

/-- **Conditional gate-engine assembly with a guard-relative `G3`.**
Given an unconditional `G1` clean run, a `G1`-guarded `G2` phase, and a
`G1`-guarded `G3` phase, the sequencer `seqM (seqM M1 M2) M3` is a clean run of
`restOKGateFn`.

Proof shape: `CleanRun.comp_cond h1 h2` gives a genuine `CleanRun` of `G1 && G2`
for the front two stages; `G3PhaseClean.guard_and` relaxes the `G3` guard to
`G1 && G2`; the second `CleanRun.comp_cond` then composes them, and the computand
`(G1 && G2) && G3` is `restOKGateFn` by `gate_decomp`. -/
theorem RestOKGateClean_of_cond2 (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : G3PhaseClean M3) :
    RestOKGateClean (seqM (seqM M1 M2) M3) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp_cond h1 h2
  have h3' : CleanRunWhen M3 len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1))
      (fun a : Fin 2 → BinStr => G3 (a 0) (a 1)) :=
    h3.guard_and
  have h123 : CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1)) :=
    CleanRun.comp_cond h12 h3'
  have hfun : (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => restOKGateFn (a 0) (a 1)) := by
    funext a
    exact gate_decomp (a 0) (a 1)
  rw [hfun] at h123
  exact h123

/-- **The exact composition used.**  This is the assembly with its true final
hypothesis: the `G3` stage is guard-relative to `G1 && G2` — the conjunction of
the verdicts behind which the sequencer enters it.  `RestOKGateClean_of_cond2`
is this theorem after `G3PhaseClean.guard_and` re-expresses a `G1`-guarded phase
as a `G1 && G2`-guarded one. -/
theorem RestOKGateClean_of_cond_and (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : CleanRunWhen M3 len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1))
      (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    RestOKGateClean (seqM (seqM M1 M2) M3) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp_cond h1 h2
  have h123 : CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1)) :=
    CleanRun.comp_cond h12 h3
  have hfun : (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => restOKGateFn (a 0) (a 1)) := by
    funext a
    exact gate_decomp (a 0) (a 1)
  rw [hfun] at h123
  exact h123

/-- **The token-level variant.**  The same assembly against `gateTokenFn`, which
agrees with `restOKGateFn` by `gateTokenFn_eq`. -/
theorem RestOKGateClean_token_of_cond2 (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : G3PhaseClean M3) :
    CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1)) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp_cond h1 h2
  have h3' : CleanRunWhen M3 len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1))
      (fun a : Fin 2 → BinStr => G3 (a 0) (a 1)) :=
    h3.guard_and
  have h123 : CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1)) :=
    CleanRun.comp_cond h12 h3'
  have hfun : (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1)) := by
    funext a
    exact gate_decomp_token (a 0) (a 1)
  rw [hfun] at h123
  exact h123

/-- **The polynomial-time payoff.**  The conditional assembly is a genuine
`PolyTime2` decision procedure for the gate stage. -/
theorem RestOKGateClean_of_cond2_polyTime2 (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : G3PhaseClean M3) :
    PolyTime2 (fun x w => restOKGateFn x w) :=
  (RestOKGateClean_of_cond2 M1 M2 M3 h1 h2 h3).toPolyTime2

/-- **Recovering the fully unconditional assembly.**  Three unconditional clean
runs are a special case: `GateBudgetPhaseClean_of_cleanRun` and
`G3PhaseClean_of_cleanRun` discharge both guards.  This is the same statement as
`RestOKGateClean_of_three`, obtained through the conditional interface, which
confirms the conditional predicates are strict relaxations. -/
theorem RestOKGateClean_of_three_cond2 (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : CleanRun M2 len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1)))
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    RestOKGateClean (seqM (seqM M1 M2) M3) :=
  RestOKGateClean_of_cond2 M1 M2 M3 h1
    (GateBudgetPhaseClean_of_cleanRun h2) (G3PhaseClean_of_cleanRun h3)

/-! ### The computand of the `G3` phase under the guard

The guard `G1` is strong enough to pin the parse, so under it the `G3` phase must
decide `inputsLt n C` for the circuit `C` parsed from the witness — equivalently,
by `inputsLt_eq_allInpOK`, the conjunction of the input-range checks over the
token list `encTokList C`, i.e. a fold over the gate tokens of `C`.  These are
*specification* facts about `G1`/`G3`, independent of any machine. -/

/-- **`G3` on a `G1`-true input is the token-index fold of the parsed circuit.**
When `G1` holds the instance decodes to `(n, s, tt)`, the witness header splits
as `(L, r)`, `parseC (L + 1) r = some (C, table)`, and the `G3` computand is
`allInpOK n (encTokList C)`. -/
theorem G3_eq_under_G1 (x w : BinStr) (h : G1 x w = true) :
    ∃ (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr),
      decInst x = some (n, s, tt) ∧
        parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table) ∧
        G3 x w = allInpOK n (encTokList C) := by
  obtain ⟨n, s, tt, C, table, hx, hp⟩ := G1_spec x w h
  refine ⟨n, s, tt, C, table, hx, hp, ?_⟩
  unfold G3
  rw [hx]
  cases hw : takeUnary w with
  | mk L r =>
      rw [hw] at hp
      simp only [hp]
      exact inputsLt_eq_allInpOK n C

/-- **`G3` as a gate-token fold.**  Under the guard the string check
`inputsLt n C` is exactly `allInpOK` over `encTokList C`, the form the index
walker consumes. -/
theorem G3_eq_inputsLt_under_G1 (x w : BinStr) (h : G1 x w = true) :
    ∃ (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr),
      decInst x = some (n, s, tt) ∧
        parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table) ∧
        G3 x w = inputsLt n C := by
  obtain ⟨n, s, tt, C, table, hx, hp⟩ := G1_spec x w h
  refine ⟨n, s, tt, C, table, hx, hp, ?_⟩
  unfold G3
  rw [hx]
  cases hw : takeUnary w with
  | mk L r =>
      rw [hw] at hp
      simp only [hp]

/-! ### The delimiter semantics of the index walk

The `G3` machine has to walk the *first complete circuit term* of the witness
and then stop, ignoring the trailing table.  Both halves of that statement are
pure facts about the token encoding, independent of any physical machine, and
they are recorded here so the machine's correctness invariant has a precise
target.

* `readTok` is the bit-level token reader: it consumes exactly one token of
  `encToks` and returns it with the remainder of the bit string.
  `readTok_encToks` says its behaviour on an encoded token list is exactly the
  list structure, so the tag walk reads the tokens of a circuit in order.
* `takeTerm` is the token-level "walk until one complete term has been
  consumed": it tracks the arity slot counter and stops the moment the counter
  returns to `0`.  `takeTerm_firstTerm` says the first complete term of
  `encTokList C ++ rest` is exactly `encTokList C` — the delimiter the machine
  needs to avoid folding in the trailing table. -/

/-- The bit-level token reader: one token of `encToks`, with the remainder.  An
`inp` token is `false` followed by a unary index (`takeUnary`, so an
unterminated index is read off the end exactly as `parseC` reads it). -/
def readTok (bs : BinStr) : Option (UCTok × BinStr) :=
  match bs with
  | [] => none
  | false :: rest => some (UCTok.inp (takeUnary rest).1, (takeUnary rest).2)
  | true :: rest =>
      match rest with
      | [] => none
      | false :: rest2 => some (UCTok.not, rest2)
      | true :: rest2 =>
          match rest2 with
          | [] => none
          | false :: rest3 => some (UCTok.and, rest3)
          | true :: rest3 => some (UCTok.or, rest3)

/-- **The reader inverts the token encoding.**  On `encToks (t :: ts) ++ table`
it returns `t` with remainder `encToks ts ++ table`. -/
theorem readTok_encToks (t : UCTok) (ts : List UCTok) (table : BinStr) :
    readTok (encToks (t :: ts) ++ table) = some (t, encToks ts ++ table) := by
  cases t <;>
    simp [readTok, encToks, tokBits, List.cons_append, List.append_assoc,
      takeUnary_encNat]

/-- The arity-slot walk: starting from `p` unfilled slots, read tokens until a
complete term has been consumed (the counter reaching `0`), and return the
tokens read.  The token that drives the counter to `0` is included; the walk
stops there. -/
def takeTerm : Nat → List UCTok → List UCTok
  | _, [] => []
  | p, t :: ts => if p = 0 then [] else t :: takeTerm (p - 1 + tokArity t) ts

@[simp] theorem takeTerm_nil (p : Nat) : takeTerm p [] = [] := rfl

theorem takeTerm_zero (ts : List UCTok) : takeTerm 0 ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [takeTerm]

theorem takeTerm_cons (p : Nat) (t : UCTok) (ts : List UCTok) (hp : p ≠ 0) :
    takeTerm p (t :: ts) = t :: takeTerm (p - 1 + tokArity t) ts := by
  simp [takeTerm, hp]

/-- `runPend` splits over a list concatenation. -/
theorem runPend_append (xs ys : List UCTok) (p : Nat) :
    runPend (xs ++ ys) p = (runPend xs p).bind (fun q => runPend ys q) := by
  induction xs generalizing p with
  | nil => simp [runPend]
  | cons t ts ih =>
      rw [List.cons_append]
      simp only [runPend]
      cases h : stepPend p t with
      | none => simp
      | some p' => simp [ih p']

/-- **The token walk follows the slot counter.**  `takeTerm` and the slot counter
`runPend` agree: after reading `ts` the walk leaves exactly the tokens of `ts`
and then continues with counter `q`, where `runPend ts p = some q`. -/
theorem takeTerm_of_runPend (ts : List UCTok) :
    ∀ (rest : List UCTok) (p q : Nat), runPend ts p = some q →
      takeTerm p (ts ++ rest) = ts ++ takeTerm q rest := by
  induction ts with
  | nil =>
      intro rest p q h
      have hpq : p = q := by simpa [runPend] using h
      rw [List.nil_append, hpq]
      simp
  | cons t ts ih =>
      intro rest p q h
      by_cases hp : p = 0
      · subst hp
        simp [runPend, stepPend] at h
      · have hstep : stepPend p t = some (p - 1 + tokArity t) := by
          simp [stepPend, hp]
        simp only [runPend, hstep] at h
        rw [List.cons_append, takeTerm_cons p t (ts ++ rest) hp,
          ih rest (p - 1 + tokArity t) q h, List.cons_append]

/-- The positive-counter step of `stepPend`. -/
theorem stepPend_of_pos {p : Nat} (hp : p ≠ 0) (t : UCTok) :
    stepPend p t = some (p - 1 + tokArity t) := by
  unfold stepPend
  simp [hp]

/-- **The counter after one circuit term.**  Reading `encTokList C` from `p + 1`
unfilled slots leaves `p`. -/
theorem runPend_encTokList (C : Circuit) (p : Nat) :
    runPend (encTokList C) (p + 1) = some p := by
  induction C generalizing p with
  | inp i =>
      simp only [encTokList, runPend, stepPend_of_pos (Nat.succ_ne_zero p), tokArity]
      simp
  | not a ih =>
      simp only [encTokList, runPend, stepPend_of_pos (Nat.succ_ne_zero p), tokArity]
      rw [show p + 1 - 1 + 1 = p + 1 by omega]
      exact ih p
  | and a b iha ihb =>
      simp only [encTokList, runPend, stepPend_of_pos (Nat.succ_ne_zero p), tokArity]
      rw [show p + 1 - 1 + 2 = p + 2 by omega]
      rw [runPend_append, show p + 2 = (p + 1) + 1 by omega, iha (p + 1)]
      simp only [Option.bind_some]
      exact ihb p
  | or a b iha ihb =>
      simp only [encTokList, runPend, stepPend_of_pos (Nat.succ_ne_zero p), tokArity]
      rw [show p + 1 - 1 + 2 = p + 2 by omega]
      rw [runPend_append, show p + 2 = (p + 1) + 1 by omega, iha (p + 1)]
      simp only [Option.bind_some]
      exact ihb p

/-- **A whole circuit is one term, advanced by one slot.**  From `p + 1` slots,
the walk over `encTokList C ++ rest` reads `encTokList C` and continues with
`p` slots on `rest`. -/
theorem takeTerm_encTokList (C : Circuit) (p : Nat) (rest : List UCTok) :
    takeTerm (p + 1) (encTokList C ++ rest) = encTokList C ++ takeTerm p rest :=
  takeTerm_of_runPend (encTokList C) rest (p + 1) p (runPend_encTokList C p)

/-- **The delimiter.**  The first complete term of `encTokList C ++ rest` is
exactly `encTokList C`, whatever follows.  This is the token-level statement a
`G3` walker must realise: stop when the arity counter returns to zero. -/
theorem takeTerm_firstTerm (C : Circuit) (rest : List UCTok) :
    takeTerm 1 (encTokList C ++ rest) = encTokList C := by
  have h := takeTerm_encTokList C 0 rest
  simpa [takeTerm_zero] using h

/-! ### Why the walk must delimit

The delimiter is not a convenience: the `G3` phase cannot simply run the index
pass over the *whole* witness remainder.  `G1` ignores everything after the first
complete term (`G1_accepts_trailing`, `G1_honest_witness`), so trailing bits are
unconstrained, and a trailing `inp` token with a large index would flip the
whole-remainder fold to `false` while `inputsLt n C` is `true`. -/

/-- **The whole-remainder token fold is not the `G3` computand.**  With `n = 1`,
`C = inp 0`, and an extra `inp 2` token after the term, `inputsLt n C` is `true`
but `allInpOK n` over the concatenation is `false`. -/
theorem full_remainder_walk_unsound :
    ∃ (n : Nat) (C : Circuit) (extra : List UCTok),
      inputsLt n C = true ∧ allInpOK n (encTokList C ++ extra) = false ∧
        extra ≠ [] :=
  ⟨1, .inp 0, [.inp 2], by decide, by decide, by simp⟩

/-- **The obstruction is reachable under `G1`.**  Take the instance
`encInst 1 0 []` and the honest witness of `inp 0` followed by the trailing
token `inp 2`.  `G1` holds (`G1` only sees the first complete term), the `G3`
check on `inp 0` is `true`, and the fold over the whole remainder is `false`. -/
theorem full_remainder_reachable_under_G1 :
    ∃ (x w : BinStr) (n : Nat) (C : Circuit) (extra : List UCTok),
      decInst x = some (n, 0, []) ∧ G1 x w = true ∧
        inputsLt n C = true ∧ allInpOK n (encTokList C ++ extra) = false ∧
          w = encNat (encC C).length ++ (encC C ++ encToks extra) := by
  refine ⟨encInst 1 0 [], encNat (encC (.inp 0)).length ++
      (encC (.inp 0) ++ encToks [UCTok.inp 2]), 1, .inp 0, [UCTok.inp 2],
    decInst_enc 1 0 [], G1_honest_witness _ _ _, by decide, by decide, rfl⟩

/-! ### What the `G3` phase still needs

`G3PhaseClean` is fully specified and the assembly above consumes it.  The one
unbuilt object is a concrete `Machine 2` inhabiting it.  The existing toolkit
splits the job into two halves that do *not* compose as they stand:

* `inpPassM` (`PVNP/GatePass.lean`) walks the tag stream on tape `1`, compares
  each `inp i` index against the unary `n` block at position `0` of tape `0` with
  the self-timed comparator `cmpResetM`, and its verdict is
  `allInpOK n rest` (`inpPass_verdict_gen`, `inpPass_start`).  It does **not**
  delimit the first circuit term, and it leaves tape `1` at the end of the
  tokens, which is not a `CleanCfg`.
* `scanTagM` (`PVNP/GateTag.lean`) walks the same tag stream and keeps the arity
  slot counter on the work tape, so it *does* know where the first complete term
  ends (`scanTagM_verdict_eq_runToks`), but it does not compare indices, and it
  also does not clean up.

The missing machine is their interleaving: a scan that, per token, (i) reads the
tag / consumes the index while comparing it against the `n` block, (ii) updates
the slot counter, stopping the walk at the first complete term, and (iii) counts
its tape-`1` excursions so that both heads can be rewound at the end
(`rewindTo0M`, `PVNP/GateRewind.lean`) and the work tape erased to all-false
(`rewindEraseM`, `PVNP/GateMachine.lean`, `rewindEraseM_cleanCfg`).  Two
structural facts make the integration non-trivial and are recorded here so the
next step is precise:

1. `cmpResetM`'s reset scratch (`work.left = replicate r true` during the reset,
  `passResetA_run`) occupies the same work-tape region as `scanTagM`'s slot
  counter, so the persistent counter must sit below a `false` separator that the
  reset reads to stop.  The reset stops at the first `false` to its left, so a
  layout `false :: replicate p true` is preserved by a comparator step.
2. the final rewind of tape `1` needs the count of net right moves made since
  position `0`, since a head cannot detect the left end of an input tape; this
  count must be emitted as a unary work run (`rewindTo0M`'s counter) alongside
  the slot counter.

On the guard `G1` the parse is known to succeed (`G1_spec`), so the walk can
assume that the first complete term is `encTokList C` (the pure token-level fact
is `runToks_encTokList_nil`), and its verdict can be identified with
`allInpOK n (encTokList C) = inputsLt n C` by `G3_eq_under_G1`. -/

/-! ### Axiom footprints -/

#print axioms G3PhaseClean_of_cleanRun
#print axioms G3PhaseClean.guard_and
#print axioms RestOKGateClean_of_cond2
#print axioms RestOKGateClean_of_cond_and
#print axioms RestOKGateClean_token_of_cond2
#print axioms RestOKGateClean_of_cond2_polyTime2
#print axioms RestOKGateClean_of_three_cond2
#print axioms G3_eq_under_G1
#print axioms G3_eq_inputsLt_under_G1
#print axioms readTok_encToks
#print axioms runPend_append
#print axioms takeTerm_of_runPend
#print axioms runPend_encTokList
#print axioms takeTerm_encTokList
#print axioms takeTerm_firstTerm
#print axioms full_remainder_walk_unsound
#print axioms full_remainder_reachable_under_G1

end PVNP
