/-
Reassembling the local MCSP verifier from clean-run parts.

`PVNP/MCSPLocalMachine.lean` splits the local verifier as

  `mcspLocalVerify x w = lenOK x && restOK x w`

(`mcspLocalVerify_eq_and`), defines the remaining machine obligation
`MCSPLocalCorePolyTime := PolyTime2 restOK`, and records that `PolyTime2` is not
closed under `&&` for arbitrary machines.  `PVNP/CleanRun.lean` supplies the
missing closure: two clean-run machines sequence into one, with computand
`f && g` and the sum of the time bounds.

This file states the reassembly precisely.  It is *conditional on the two
engines existing*:

* `LenOKClean M` — `M` is a clean-run `Machine 2` deciding `lenOK` (the
  instance-only length test `tt.length = 2 ^ n`);
* `RestOKClean M` — `M` is a clean-run `Machine 2` deciding `restOK` (the
  parse-and-check engine).

From those hypotheses it derives `PolyTime2 (fun x w => lenOK x && restOK x w)`
and hence `MCSPLocalVerifierPolyTime`.  It does **not** construct the two
engines: `restOK` in particular needs the parser and local checker as explicit
machines, which remain open (the same gap recorded in
`PVNP/MCSPLocalMachine.lean`).  Because `lenOK` ignores the witness, a clean
`Machine 1` engine for it may be lifted with `CleanRun.lift12`; the last theorem
below does that automatically.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.CleanRun` and
`PVNP.MCSPLocalMachine`.
-/
import PVNP.CleanRun
import PVNP.MCSPLocalMachine

namespace PVNP

/-- The length measure of `PolyTime2`, named so it can be passed to `CleanRun`. -/
abbrev len2 : (Fin 2 → BinStr) → Nat := fun a => (a 0).length + (a 1).length

/-- `lenOK` is decided by the clean-run machine `M`. -/
def LenOKClean (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => lenOK (a 0))

/-- `restOK` is decided by the clean-run machine `M`. -/
def RestOKClean (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => restOK (a 0) (a 1))

/-- A clean-run machine for the instance-only `lenOK` may be given as a
`Machine 1`; it lifts to a `Machine 2` clean run with the full `len2` measure. -/
theorem LenOKClean.of_lift12 (M : Machine 1)
    (h : CleanRun M (fun a : Fin 1 → BinStr => (a 0).length)
      (fun a : Fin 1 → BinStr => lenOK (a 0))) :
    LenOKClean (PVNP.lift12 M) := by
  refine (CleanRun.lift12 h).mono ?_
  intro a
  dsimp only [len2]
  omega

/-- **`MCSPLocalCorePolyTime` from a clean-run `restOK` engine.** -/
theorem MCSPLocalCorePolyTime_of_clean (M : Machine 2) (h : RestOKClean M) :
    MCSPLocalCorePolyTime :=
  h.toPolyTimeK

/-- **The reassembly, as a `PolyTime2` statement.**  Given clean-run engines for
the two factors, their conjunction is polynomial time — via the sequencer
`seqM`, in the sum of the two time bounds. -/
theorem MCSPLocalVerifierPolyTime_and_of_clean (Mlen Mrest : Machine 2)
    (hLen : LenOKClean Mlen) (hRest : RestOKClean Mrest) :
    PolyTime2 (fun x w => lenOK x && restOK x w) :=
  (CleanRun.comp hLen hRest).toPolyTimeK

/-- **The reassembled verifier.**  Given clean-run engines for `lenOK` and
`restOK`, the local MCSP verifier is polynomial time. -/
theorem MCSPLocalVerifierPolyTime_of_clean (Mlen Mrest : Machine 2)
    (hLen : LenOKClean Mlen) (hRest : RestOKClean Mrest) :
    MCSPLocalVerifierPolyTime :=
  mcspLocalVerifierPolyTime_iff.mpr
    (MCSPLocalVerifierPolyTime_and_of_clean Mlen Mrest hLen hRest)

/-- **The reassembled verifier, with an instance-only `lenOK` engine.**  The
`lenOK` machine reads only tape `0`; it is lifted to two tapes and relaxed to
the `len2` measure automatically. -/
theorem MCSPLocalVerifierPolyTime_of_clean_lift (Mlen : Machine 1) (Mrest : Machine 2)
    (hLen : CleanRun Mlen (fun a : Fin 1 → BinStr => (a 0).length)
      (fun a : Fin 1 → BinStr => lenOK (a 0)))
    (hRest : RestOKClean Mrest) :
    MCSPLocalVerifierPolyTime :=
  MCSPLocalVerifierPolyTime_of_clean (PVNP.lift12 Mlen) Mrest
    (LenOKClean.of_lift12 Mlen hLen) hRest

/-! ### Axiom footprints -/

#print axioms LenOKClean.of_lift12
#print axioms MCSPLocalCorePolyTime_of_clean
#print axioms MCSPLocalVerifierPolyTime_and_of_clean
#print axioms MCSPLocalVerifierPolyTime_of_clean
#print axioms MCSPLocalVerifierPolyTime_of_clean_lift

end PVNP
