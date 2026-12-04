# 43 — Third audit: three prose overclaims, corrected

An independent audit of the newest merges found no false theorems but three places where prose
claimed more than the proofs. All three are corrected in place.

## Fixed

**1. `parseStart` was described as the header's output.** `PVNP/GateG1Parse.lean`'s `parseStart`
docstring said it was "after the header machine has consumed the unary header". It is not:
`g1HdrM_run` leaves `⟨replicate L true, false, []⟩`, while `parseStart` needs
`restWork L [] = ⟨[], decide (0 < 2L), replicate (2L−1) true ++ [false]⟩`. The simulation from
`parseStart` is genuine (the encoding `G1Enc` pins the configuration), but no machine reaches that
configuration yet — that handoff is the open phase, already documented at the end of the file. The
docstring now says this explicitly, and `g1ParseM_run_from_header`'s docstring explains the name.

**2. `TermCount`'s header claimed end-to-end halting.** It said the machine "stops right after `encC C`
... final unary run has length `C.numGates`". Only the local `check_zero` is proved; the list-level
`C`-induction is open. The paragraph is now labelled "intended end-to-end behaviour, proved here only
at the token level".

**3. `CNFFrame`'s state-count argument read as a lower bound.** "A `Fin 21` machine cannot have both"
is true only under the verbatim-core restriction; a from-scratch design could pad. The text now scopes
the claim to the verbatim construction and says plainly that it is not a lower bound.

## Confirmed sound

The audit checked and cleared: `G1Enc` is not vacuous (state/inputs/work pinned; tape 0 never read);
all four `fuel_*_lt` are strictly decreasing with no off-by-one; `gateInc = 2p+2g+5` and the token
compositions are exact; `pop_inp_underflow` really rejects; the hitting-set development is not an
artefact (`constOne` is in the family, all nine affine maps are covered, the family is exactly the 43
intended polynomials); the G3 obstruction witness is valid; and the whole library's axiom hygiene
remains within `propext`/`Quot.sound`/`Classical.choice`.

Main build: 140 jobs.
