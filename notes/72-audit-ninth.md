# 72 — Ninth audit: promise mismatch, silent sorryAx, and the build gate

The audit of the ninth-swarm material found two real problems and two process gaps; all are addressed.

## Fixed

**1. Grover paired two different promises.** `groverIteration` solves the exactly-one problem while the
classical adversary used zero-or-one; under exactly-one three queries suffice, so "1 vs 4" was not a
separation for one problem. The file is restated ([note 63](63-grover4.md)): `grover4_separation` is
entirely exactly-one (1 quantum query vs 3 deterministic), with `DTree.depth` and
`path_length_le_depth` replacing a total-node count; zero-or-one is a separate section with its correct
four-query bound, and the header says plainly that a single query cannot detect the zero case.

**2. A timed-out `decide` introduces `sorryAx` without the word `sorry`.** The audit caught exactly this
in an early HittingSet2 revision. The final HittingSet2 has axiom-free `decide` checks and prints
footprints; and the build gate below now makes the failure impossible to miss.

**3. The axiom audit was not in the default build.** `lakefile.toml` now lists `PVNP.Audit` in
`defaultTargets`, and Audit.lean carries `#print axioms` for every new module (parity, quantum, CNF,
MCSP, gate files). `lake build` reports footprints for them; a `sorryAx` now fails the build.

**4. DJBounded missing footprints** — added.

## Verified

* CNFOr's `EmitsBigPrefix` residual is exactly the residual, not vacuous; `catM` preserves the tape.
* ParityFormula's recursion, `L(1),L(2),L(4) = 1,4,16`, closed form and 9/8 bound check out.
* HiddenShift's circuits expand to `|s⟩` for `s = 0, 1`; the Walsh coefficients are ±2.
* The fenced emitter's phase bookkeeping is the one genuinely unfinished proof; its exact run is now
  merged and the first-halt gap is recorded in [note 71](71-big-prefix-run.md).

Main build: 178 jobs with the audit included.
