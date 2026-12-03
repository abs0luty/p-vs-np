/-
Semantic foundations for the `G1` phase machine.

`G1` (PVNP/GateDecomp.lean) is the structural/parse factor of the gate stage:

    G1 x w = match decInst x with
             | none => false
             | some (n, s, tt) =>
                 match takeUnary w with
                 | (L, r) =>
                     match parseC (L + 1) r with
                     | none => false
                     | some (C, table) => true

This file pins down exactly *what function* a machine must decide, and proves
the parser facts a validator needs.

Two semantic facts about `parseC` drive everything, and both differ from a
naive "the block is exactly `encC C`" reading:

* `decInst` is total (`decInst_always_some`), so the `none` arm of `G1` is
  unreachable and `G1 x w` does not depend on `x` at all (`G1_eq`).
* `parseC` is a **prefix** parser with *permissive* inputs.  `parseC _ (false ::
  rest)` always succeeds, with index `(takeUnary rest).1` and remainder
  `(takeUnary rest).2` — even when the unary index runs off the end.  Stray
  bits after a complete circuit are left as the remainder.  Hence
  `(parseC F r).isSome` holds whenever *some* complete (permissive) term is a
  prefix of `r` at nesting depth `≤ F`.

`RawParse F bs C r` is the graph of `parseC`.  Main results:

* `parseC_eq_raw` — `parseC F bs = some (C, r) ↔ RawParse F bs C r`;
* `RawParse_depth_le` / `RawParse_depth_le_length` — the fuel is a *depth*
  bound and the depth of a parsed term is at most the number of bits consumed,
  hence at most the block length;
* `RawParse_replay` — a parse replays at any larger fuel that still dominates
  the depth (a `RawParse` form of `parseC_mono`);
* `parseC_large` — if any fuel parses, fuel `bs.length + 1` parses (the "fuel
  at least the block length is enough" fact);
* `parseC_enc_depth` / `parseC_enc_isSome` — `encC C` parses at any fuel
  `≥ C.depth`;
* `G1_eq` / `G1_eq_parseC` — the exact computand of the phase machine.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateDecomp`.
-/
import PVNP.GateDecomp

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## `decInst` is total, so `G1` ignores `x` -/

/-- `decInst` never returns `none`: it is definitionally `some`. -/
theorem decInst_always_some (bs : BinStr) : ∃ p, decInst bs = some p :=
  ⟨_, rfl⟩

/-- Peel a `some`-equality of pairs. -/
theorem some_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : some (a, b) = (some (a', b') : Option (α × β))) : a = a' ∧ b = b' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- `decInst` is never `none`. -/
theorem decInst_ne_none (bs : BinStr) : decInst bs ≠ none := by
  obtain ⟨p, hp⟩ := decInst_always_some bs
  rw [hp]; simp

/-- **`G1` does not depend on the instance tape.**  The `decInst x = none` arm is
dead, and the surviving arm reads only `w`. -/
theorem G1_eq (x w : BinStr) :
    G1 x w = (match takeUnary w with
              | (L, r) =>
                  match parseC (L + 1) r with
                  | none => false
                  | some (C, table) => true) := by
  unfold G1
  split
  · rename_i hnone
    exact absurd hnone (decInst_ne_none x)
  · rename_i n s tt _hsome
    rfl

/-- The `match`-guard is exactly `isSome`. -/
theorem parseC_guard_isSome (F : Nat) (r : BinStr) :
    (match parseC F r with | none => false | some (C, table) => true)
      = (parseC F r).isSome := by
  cases parseC F r with
  | none => rfl
  | some p =>
      obtain ⟨C, table⟩ := p
      rfl

/-- `G1` is the `isSome` of `parseC` at fuel `L + 1`, where `L` is the unary
length in `w`. -/
theorem G1_eq_parseC (x w : BinStr) :
    G1 x w = (parseC ((takeUnary w).1 + 1) (takeUnary w).2).isSome := by
  rw [G1_eq]
  obtain ⟨L, r⟩ := takeUnary w
  exact parseC_guard_isSome (L + 1) r

/-! ## The graph of `parseC` -/

/-- `RawParse F bs C r` records exactly one successful `parseC` call: from bit
string `bs` at fuel `F` the parser returns `(C, r)`.  The `inp` constructor uses
`takeUnary`, so it captures both the terminated index `encNat i` and the runaway
index (all remaining bits `true`). -/
inductive RawParse : Nat → BinStr → Circuit → BinStr → Prop where
  | inp (F : Nat) (i : Nat) (r rs : BinStr) :
      takeUnary rs = (i, r) →
      RawParse (F + 1) (false :: rs) (.inp i) r
  | not (F : Nat) (a : Circuit) (r rs : BinStr) :
      RawParse F rs a r →
      RawParse (F + 1) (true :: false :: rs) (.not a) r
  | and (F : Nat) (a b : Circuit) (r1 r2 rs : BinStr) :
      RawParse F rs a r1 →
      RawParse F r1 b r2 →
      RawParse (F + 1) (true :: true :: false :: rs) (.and a b) r2
  | or (F : Nat) (a b : Circuit) (r1 r2 rs : BinStr) :
      RawParse F rs a r1 →
      RawParse F r1 b r2 →
      RawParse (F + 1) (true :: true :: true :: rs) (.or a b) r2

/-- **`parseC` is exactly the `RawParse` relation** (forward direction). -/
theorem parseC_some_raw : ∀ (F : Nat) (bs : BinStr) (C : Circuit) (r : BinStr),
    parseC F bs = some (C, r) → RawParse F bs C r := by
  intro F
  induction F with
  | zero => intro bs C r h; simp [parseC] at h
  | succ f ih =>
      intro bs C r h
      cases bs with
      | nil => simp [parseC] at h
      | cons b rest =>
          cases b with
          | false =>
              simp only [parseC] at h
              cases htu : takeUnary rest with
              | mk i r' =>
                  simp only [htu] at h
                  obtain ⟨rfl, rfl⟩ := some_pair_inj h
                  exact RawParse.inp f i r' rest htu
          | true =>
              cases rest with
              | nil => simp [parseC] at h
              | cons b2 rest2 =>
                  cases b2 with
                  | false =>
                      simp only [parseC] at h
                      cases h1 : parseC f rest2 with
                      | none => rw [h1] at h; simp at h
                      | some q =>
                          rw [h1] at h; simp only at h
                          obtain ⟨a, r'⟩ := q
                          obtain ⟨rfl, rfl⟩ := some_pair_inj h
                          exact RawParse.not f a r' rest2 (ih rest2 a r' h1)
                  | true =>
                      cases rest2 with
                      | nil => simp [parseC] at h
                      | cons b3 rest3 =>
                          cases b3 with
                          | false =>
                              simp only [parseC] at h
                              cases h1 : parseC f rest3 with
                              | none => rw [h1] at h; simp at h
                              | some q =>
                                  rw [h1] at h; simp only at h
                                  obtain ⟨a, r1⟩ := q
                                  cases h2 : parseC f r1 with
                                  | none => rw [h2] at h; simp at h
                                  | some q2 =>
                                      rw [h2] at h; simp only at h
                                      obtain ⟨b, r2⟩ := q2
                                      obtain ⟨rfl, rfl⟩ := some_pair_inj h
                                      exact RawParse.and f a b r1 r2 rest3
                                        (ih rest3 a r1 h1) (ih r1 b r2 h2)
                          | true =>
                              simp only [parseC] at h
                              cases h1 : parseC f rest3 with
                              | none => rw [h1] at h; simp at h
                              | some q =>
                                  rw [h1] at h; simp only at h
                                  obtain ⟨a, r1⟩ := q
                                  cases h2 : parseC f r1 with
                                  | none => rw [h2] at h; simp at h
                                  | some q2 =>
                                      rw [h2] at h; simp only at h
                                      obtain ⟨b, r2⟩ := q2
                                      obtain ⟨rfl, rfl⟩ := some_pair_inj h
                                      exact RawParse.or f a b r1 r2 rest3
                                        (ih rest3 a r1 h1) (ih r1 b r2 h2)

/-- **`parseC` is exactly the `RawParse` relation** (backward direction). -/
theorem raw_parseC : ∀ {F : Nat} {bs : BinStr} {C : Circuit} {r : BinStr},
    RawParse F bs C r → parseC F bs = some (C, r) := by
  intro F bs C r h
  induction h with
  | inp F i r rs htu =>
      simp [parseC, htu]
  | not F a r rs _ ih =>
      simp only [parseC]
      rw [ih]
  | and F a b r1 r2 rs _ _ iha ihb =>
      simp only [parseC]
      rw [iha]
      simp only
      rw [ihb]
  | or F a b r1 r2 rs _ _ iha ihb =>
      simp only [parseC]
      rw [iha]
      simp only
      rw [ihb]

/-- **Graph equality**: `parseC F bs = some (C, r)` iff `RawParse F bs C r`. -/
theorem parseC_eq_raw (F : Nat) (bs : BinStr) (C : Circuit) (r : BinStr) :
    parseC F bs = some (C, r) ↔ RawParse F bs C r :=
  ⟨parseC_some_raw F bs C r, raw_parseC⟩

/-! ## Depth, the fuel bound -/

/-- Structural depth of a circuit: an input has depth `1`, every gate adds one
level.  (The fuel of `parseC` is exactly this depth bound.) -/
def depthOf : Circuit → Nat
  | .inp _ => 1
  | .and a b => max (depthOf a) (depthOf b) + 1
  | .or a b => max (depthOf a) (depthOf b) + 1
  | .not a => depthOf a + 1

/-- **The fuel is a depth bound.** -/
theorem RawParse_depth_le : ∀ {F : Nat} {bs : BinStr} {C : Circuit} {r : BinStr},
    RawParse F bs C r → depthOf C ≤ F := by
  intro F bs C r h
  induction h with
  | inp F i r rs _ =>
      simp [depthOf]
  | not F a r rs _ ih =>
      simp only [depthOf]
      omega
  | and F a b r1 r2 rs _ _ iha ihb =>
      simp only [depthOf]
      omega
  | or F a b r1 r2 rs _ _ iha ihb =>
      simp only [depthOf]
      omega

/-- The remainder of a parse is no longer than its input. -/
theorem RawParse_suffix_len : ∀ {F : Nat} {bs : BinStr} {C : Circuit} {r : BinStr},
    RawParse F bs C r → r.length ≤ bs.length := by
  intro F bs C r h
  induction h with
  | inp F i r rs htu =>
      have hle := takeUnary_len_le rs
      have hr : r.length = (takeUnary rs).2.length := by rw [htu]
      simp only [List.length_cons]
      omega
  | not F a r rs _ ih =>
      simp only [List.length_cons]
      omega
  | and F a b r1 r2 rs _ _ iha ihb =>
      simp only [List.length_cons]
      omega
  | or F a b r1 r2 rs _ _ iha ihb =>
      simp only [List.length_cons]
      omega

/-- **The depth is at most the input length.** -/
theorem RawParse_depth_le_length : ∀ {F : Nat} {bs : BinStr} {C : Circuit} {r : BinStr},
    RawParse F bs C r → depthOf C ≤ bs.length := by
  intro F bs C r h
  induction h with
  | inp F i r rs _ =>
      simp only [depthOf, List.length_cons]
      omega
  | not F a r rs _ ih =>
      simp only [depthOf, List.length_cons]
      omega
  | and F a b r1 r2 rs h1 h2 iha ihb =>
      have hsuf : r1.length ≤ rs.length := RawParse_suffix_len h1
      simp only [depthOf, List.length_cons]
      omega
  | or F a b r1 r2 rs h1 h2 iha ihb =>
      have hsuf : r1.length ≤ rs.length := RawParse_suffix_len h1
      simp only [depthOf, List.length_cons]
      omega

/-- **Replay a parse at any fuel that dominates the depth.** -/
theorem RawParse_replay : ∀ {F : Nat} {bs : BinStr} {C : Circuit} {r : BinStr},
    RawParse F bs C r → ∀ F', depthOf C ≤ F' → RawParse F' bs C r := by
  intro F bs C r h
  induction h with
  | inp F i r rs htu =>
      intro F' hF
      have h1 : 1 ≤ F' := by
        have := hF; simp only [depthOf] at this; omega
      rcases F' with _ | f'
      · omega
      exact RawParse.inp f' i r rs htu
  | not F a r rs _ ih =>
      intro F' hF
      rcases F' with _ | f'
      · have := hF; simp only [depthOf] at this; omega
      have hda : depthOf a ≤ f' := by
        simp only [depthOf] at hF; omega
      exact RawParse.not f' a r rs (ih f' hda)
  | and F a b r1 r2 rs _ _ iha ihb =>
      intro F' hF
      rcases F' with _ | f'
      · have := hF; simp only [depthOf] at this; omega
      have ha : depthOf a ≤ f' := by simp only [depthOf] at hF; omega
      have hb : depthOf b ≤ f' := by simp only [depthOf] at hF; omega
      exact RawParse.and f' a b r1 r2 rs (iha f' ha) (ihb f' hb)
  | or F a b r1 r2 rs _ _ iha ihb =>
      intro F' hF
      rcases F' with _ | f'
      · have := hF; simp only [depthOf] at this; omega
      have ha : depthOf a ≤ f' := by simp only [depthOf] at hF; omega
      have hb : depthOf b ≤ f' := by simp only [depthOf] at hF; omega
      exact RawParse.or f' a b r1 r2 rs (iha f' ha) (ihb f' hb)

/-- **Fuel `|bs| + 1` is enough.**  If some fuel parses `bs`, then fuel `bs.length + 1`
parses it.  (`RawParse_depth_le_length` would give `|bs|`, but the extra unit is the form used
downstream.) -/
theorem parseC_large (F : Nat) (bs : BinStr)
    (h : (parseC F bs).isSome) : (parseC (bs.length + 1) bs).isSome = true := by
  cases hp : parseC F bs with
  | none => rw [hp] at h; simp at h
  | some p =>
      obtain ⟨C, r⟩ := p
      have hraw : RawParse F bs C r := parseC_some_raw F bs C r hp
      have hdepth : depthOf C ≤ bs.length := RawParse_depth_le_length hraw
      have hge : depthOf C ≤ bs.length + 1 := by omega
      have hraw' : RawParse (bs.length + 1) bs C r := RawParse_replay hraw (bs.length + 1) hge
      rw [raw_parseC hraw']
      rfl

/-- **`encC C` parses at any fuel that dominates its depth.** -/
theorem parseC_enc_depth : ∀ (C : Circuit) (rest : BinStr) (F : Nat),
    depthOf C ≤ F → parseC F (encC C ++ rest) = some (C, rest) := by
  intro C
  induction C with
  | inp i =>
      intro rest F hF
      rcases F with _ | f
      · have := hF; simp only [depthOf] at this; omega
      show parseC (f + 1) (false :: (encNat i ++ rest)) = some (.inp i, rest)
      simp only [parseC]
      rw [takeUnary_encNat]
  | not a ih =>
      intro rest F hF
      rcases F with _ | f
      · have := hF; simp only [depthOf] at this; omega
      have hda : depthOf a ≤ f := by simp only [depthOf] at hF; omega
      show parseC (f + 1) (true :: false :: (encC a ++ rest)) = some (.not a, rest)
      simp only [parseC]
      rw [ih rest f hda]
  | and a b iha ihb =>
      intro rest F hF
      rcases F with _ | f
      · have := hF; simp only [depthOf] at this; omega
      have ha : depthOf a ≤ f := by simp only [depthOf] at hF; omega
      have hb : depthOf b ≤ f := by simp only [depthOf] at hF; omega
      show parseC (f + 1) (true :: true :: false :: (encC a ++ encC b ++ rest))
        = some (.and a b, rest)
      simp only [parseC, List.append_assoc]
      rw [iha (encC b ++ rest) f ha]
      simp only
      rw [ihb rest f hb]
  | or a b iha ihb =>
      intro rest F hF
      rcases F with _ | f
      · have := hF; simp only [depthOf] at this; omega
      have ha : depthOf a ≤ f := by simp only [depthOf] at hF; omega
      have hb : depthOf b ≤ f := by simp only [depthOf] at hF; omega
      show parseC (f + 1) (true :: true :: true :: (encC a ++ encC b ++ rest))
        = some (.or a b, rest)
      simp only [parseC, List.append_assoc]
      rw [iha (encC b ++ rest) f ha]
      simp only
      rw [ihb rest f hb]

/-- **`encC C` parses at any fuel that dominates its depth**, `isSome` form. -/
theorem parseC_enc_isSome (C : Circuit) (rest : BinStr) (F : Nat)
    (hF : depthOf C ≤ F) : (parseC F (encC C ++ rest)).isSome = true := by
  rw [parseC_enc_depth C rest F hF]
  rfl

/-- The depth of a circuit is at most the length of its encoding. -/
theorem depthOf_le_encC_len (C : Circuit) : depthOf C ≤ (encC C).length := by
  induction C with
  | inp i =>
      simp only [depthOf, encC, List.length_cons]
      have : (encNat i).length = i + 1 := by
        simp [encNat]
      omega
  | not a ih =>
      simp only [depthOf, encC, List.length_cons]
      omega
  | and a b iha ihb =>
      simp only [depthOf, encC, List.length_cons, List.length_append]
      omega
  | or a b iha ihb =>
      simp only [depthOf, encC, List.length_cons, List.length_append]
      omega

/-- **`parseC` inverts `encC` at fuel `(encC C).length + 1`** — the canonical
"one unit of fuel to spare" statement, now as a corollary of the depth bound. -/
theorem parseC_enc_len_fuel (C : Circuit) (rest : BinStr) :
    parseC ((encC C).length + 1) (encC C ++ rest) = some (C, rest) :=
  parseC_enc_depth C rest _ (by have := depthOf_le_encC_len C; omega)

/-- **`G1` accepts the canonical witness** `encNat |encC C| ++ (encC C ++ table)`.
This is the shape `localWitness` produces, so the phase function accepts at least
every honest witness. -/
theorem G1_honest_witness (x : BinStr) (C : Circuit) (table : BinStr) :
    G1 x (encNat (encC C).length ++ (encC C ++ table)) = true := by
  rw [G1_eq_parseC]
  have htu : takeUnary (encNat (encC C).length ++ (encC C ++ table))
      = ((encC C).length, encC C ++ table) := takeUnary_encNat _ _
  rw [htu, parseC_enc_len_fuel C table]
  rfl

/-- **`G1` accepts trailing bits after a complete circuit.**  With witness
`encNat 1 ++ (encC (inp 0) ++ [true, true, true])`, the header number is `1` and
`parseC 2` parses `encC (inp 0)` and returns the trailing `[true,true,true]` as
its remainder, so `G1` is `true`.  Hence a `G1`-deciding machine must *not*
reject trailing bits; the "trailing bits reject" behaviour belongs to a
different (whole-block) predicate. -/
theorem G1_accepts_trailing :
    G1 [] (encNat 1 ++ (encC (.inp 0) ++ [true, true, true])) = true := by
  rw [G1_eq_parseC]
  rw [takeUnary_encNat]
  have h := parseC_enc_depth (.inp 0) [true, true, true] 2 (by simp [depthOf])
  rw [h]
  rfl

/-- **`G1` accepts a runaway `inp` index.**  `parseC _ (false :: rest)` succeeds
with index `(takeUnary rest).1`, so a witness whose block is `false` followed by
an unterminated unary run is accepted (`inp` with the index read off the end). -/
theorem G1_accepts_runaway_inp :
    G1 [] (encNat 1 ++ [false, true, true]) = true := by
  rw [G1_eq_parseC]
  rw [takeUnary_encNat]
  -- parseC 2 (false :: true :: true) = some (inp 2, [])
  show (parseC 2 ([false] ++ [true, true])).isSome = true
  rfl

/-! ### What a `G1` phase machine still needs

The pure computand is fixed by `G1_eq_parseC`: a machine must decide
`(parseC ((takeUnary w).1 + 1) (takeUnary w).2).isSome` on the witness tape and
leave a clean configuration.  The parser facts above say exactly what that
requires.  A conforming `Machine 2` (still to be built) must:

1. **Header phase.**  Scan the unary prefix of `w`, remembering `L` as a unary
   run, and stopping after the terminating `false` (an unterminated run makes
   the block empty, which `parseC` rejects — see `G1_eq_parseC`).
2. **Block phase.**  Run the greedy left-to-right circuit parser on the block
   `r = (takeUnary w).2`, maintaining the arity slot stack.  By `parseC_eq_raw`
   this is exactly `RawParse`, and the `parseC` fuel `L + 1` corresponds, via
   `RawParse_depth_le`, to the depth bound `depthOf C ≤ L + 1`.  So the machine
   must additionally prime a *fuel* counter with `L + 1` and reject when a gate
   would recurse past it; this is the only difference from a plain prefix
   parser (`RawParse_replay` shows the fuel is the sole role of the numeral).
   Stray bits after a complete term are ignored (`parseC` returns the first
   complete term; trailing data is its remainder), and a runaway `inp` index is
   accepted (`RawParse.inp` covers it).
3. **Cleanup.**  Rewind both input heads to `0` (`lenM`/`rewindTo0M` on the
   measured length) and erase the work stack to all-`false`
   (`rewindEraseM`-style left scan).

The gap for `G1CleanTarget` is precisely the tape engineering of these three
phases together with `Absorbing`, first-halt and the polynomial time bound; the
*pure* correctness (what to compute, and the fuel/depth semantics) is the
content of this file. -/

/-! ### Axiom footprints -/

#print axioms decInst_ne_none
#print axioms G1_eq
#print axioms G1_eq_parseC
#print axioms parseC_eq_raw
#print axioms raw_parseC
#print axioms parseC_some_raw
#print axioms RawParse_depth_le
#print axioms RawParse_suffix_len
#print axioms RawParse_depth_le_length
#print axioms RawParse_replay
#print axioms parseC_large
#print axioms parseC_enc_depth
#print axioms parseC_enc_isSome
#print axioms depthOf_le_encC_len
#print axioms parseC_enc_len_fuel
#print axioms G1_honest_witness

end PVNP
