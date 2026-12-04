# 47 — Fourth audit: the G1 composite's computand is still open

An independent audit of the 2026-12-04 merges confirmed the state and checked the details that had
accumulated.

## The one genuine finding (already disclosed)

`g1M` is assembled and absorbing, and its header sub-run is proved, but no theorem connects
`mOk → handoff → sP0 → accept`. `g1HoM_run` and `g1ParseM_run_after_header_G1` are separate machines, so
the merged "composite machine" proves nothing yet about `G1`. The file says this plainly; the audit's
value is confirming it is the *only* such gap.

Two glue lemmas are needed: the handoff first-halt/state-range fact, and a sub-simulation of the
parse phase **as embedded in `g1M`** (offset states, different `step`). The second was not on the
earlier list and is now explicit: `run_agree` transfers verdicts between machines only at the same
state type, so an embedded-parse simulation is required in addition to `Tape.Agree` transfer.

## Cleared

* `Tape.Agree` is genuinely strong enough for the verdict: `run_agree` gives equal state and input
  tapes at every time, and `isHalt`/`accept` depend only on state. The missing piece is the explicit
  transfer lemma, not a flaw in the relation.
* The doubling is off-by-one-free: `hoRSteps L 0 = 3L²+13L`, total `3L²+15L+7`, matching the docstring.
* `fuelC` matches the token budgets exactly; the `and`/`or` case is one continuation plus one halt at
  pending 1, not two halts — the audit's phrasing correction stands; the `∃ r'` weakening touches only
  `work.right`, so `work.left` is exact.
* The disjunct driver's time and `dropLast` claims are exact, and `guardedClauses` is literally the
  same definition `orCNF` uses (so the membership proof is not relying on a placement coincidence).
* The formula-size histograms were re-derived from the raw `size_table_hex` tables and match
  `RESULTS.md` and Towell's quoted strings, including the 114@15 weight split. Brute force at n = 2
  reproduces the DP with zero discrepancies.
* Axiom hygiene: 627 printed footprints, all within `{propext}`, `{propext, Quot.sound}`, or
  `{propext, Classical.choice, Quot.sound}`; no forbidden declarations.

Main build: 144 jobs.
