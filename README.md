# P vs NP: a machine-checked formulation, and experiments toward the question

This repository is a working formulation of P vs NP, built to be attacked from
several directions. It contains an explicit deterministic machine model with the
classes P and NP over languages, the polynomial hierarchy, a Cook–Levin fragment
over a Tseitin encoding, and a Karp–Lipton fragment. Everything is Lean 4 with no
`sorry` and no user axioms, and the axiom audit is part of the build.

Alongside the formalisation are experiments in directions that could sharpen a
proof of either P = NP or P ≠ NP: the barrier theorems and what escapes them,
audits of claimed resolutions, average-case search, and subexponential attacks on
related problems. The aim is not to announce a resolution but to make the
question, and every proposed route to it, precise enough to check.

## The formulation

The development has two layers, deliberately separate.

**Abstract.** `PVNP/Basic.lean` takes polynomial time as a primitive `Model`,
which keeps the reduction theory independent of any particular machine:
languages, `MemP`, `MemNP`, `Reduces`, NP-hard and NP-complete. The theorems
there are about the implication structure of the problem, not about a runtime
measure.

**Explicit.** `PVNP/Complexity.lean` supplies the machine model the concrete
results are proved in. A machine has a finite control `Fin Q`, a start state, a
halting predicate, an accepting predicate, and a deterministic transition
reading `k` read-only input tapes and one work tape; `stepCfg` is one macro-step
and `run M t c` iterates it.

The one modelling condition that is not optional is `Absorbing`: a halting state
must be a fixed point of the transition. Without it, `PolyTimeK`'s existential
halting time is degenerate — an alternating two-state machine matches every
Boolean function — and `P` and `NP` both become the class of all languages. The
repair is proved to make the verdict time-independent (`Absorbing.run_halt_state`,
`Absorbing.accept_stable`), the excluded witness is explicit (`loopM`), and the
old predicate's collapse is kept as a theorem rather than deleted
(`PVNP/Degeneracy.lean`). This is documented in `notes/23-model-degeneracy.md`.

On that model:

* `InP` and `InNP` are defined over `BinStr → Prop`; `P ⊆ NP` is proved with the
  lifted-machine construction (`lift12`).
* `PVNP/PH.lean` defines `Sigma`/`Pi` by structural recursion (`Sigma 0 = P`,
  `Sigma 1 = NP`) and proves the collapse from `P = NP`; the general-`k` half
  uses the explicit simulation hypothesis `PairBridge`.
* `PVNP/CookLevin.lean` builds a circuit-verifier interface over the Tseitin
  encoding and proves the reduction of an `NP` language to CNF satisfiability,
  conditional on the isolated machine→circuit obligation `MachineToCircuit`.
* `PVNP/KarpLipton.lean` defines `PFormula` (polynomial-size formulas over the
  fanout-free `Circuit` syntax — a subset of P/poly) and `PAdvice`
  (polynomial advice), proves their closure properties and `P ⊆ P/poly` in
  advice form, and reduces `Π₂` to a polynomial-bounded universal quantifier
  over a circuit family under `NP ⊆ P/poly`, isolating the remaining
  verification step as `KLVerification`.

## Status

| Claim | Status |
| --- | --- |
| P ⊆ NP | proved in Lean, conditional on `Model` |
| P closed under ≤p | proved in Lean, conditional on `Model` |
| NP closed under ≤p | proved in Lean, conditional on `Model` |
| ≤p is a preorder | proved in Lean |
| NP-hard ∩ P ≠ ∅ ⟹ P = NP | proved in Lean |
| P closed under complement, ∪, ∩ | proved in Lean |
| P = NP ⟹ NP = coNP | proved in Lean |
| NP ≠ coNP ⟹ P ≠ NP | proved in Lean |
| padded SAT ∈ P ⟹ SAT ∈ P (Ladner padding fragment) | proved in Lean, conditional on `Model` + efficient padding |
| SAT ∉ P ⟹ padded SAT ∉ P, and padded SAT is NP-hard | proved in Lean |
| P ⊆ NP in the explicit machine model | proved in Lean, no `Model` hypothesis |
| even-length strings ∈ P and ∈ NP by an explicit machine | proved in Lean |
| P closed under complement in the explicit model | proved in Lean |
| P ⊆ Σ_k and P ⊆ Π_k | proved in Lean |
| P = NP ⟹ Σ_k ⊆ P (collapse of the hierarchy) | proved at level 1; general `k` from `PairBridge` |
| Cook–Levin reduction to SAT | proved over netlists, unconditional at the language level |
| CNF family for an NP language has polynomial size | proved in Lean (`CNFPolySize`, unconditional) |
| CNF map is a polynomial-time machine (`CNFMapPolyTime`) | **open**; serialiser + emitter proved on a test family (`cnfMapPolyTime_unitBitCNF`) |
| P ⊆ P/poly in circuit form (`InP L → PPoly L`) | proved in Lean, unconditional |
| verifier compute-circuit (`PolyTime2 → polynomial-size netlists`) | proved in Lean, with explicit gate-list bound |
| permanent ∈ VNP (characteristic 0 or > n) | proved in Lean |
| tableau circuit: satisfiable ⇔ accepting run | proved in Lean |
| tableau circuit gate count | proved: explicit `O(T³)` bound |
| NP ⊆ P/poly ∧ `KLVerification` ⟹ Π₂ ⊆ Σ₂ | proved in Lean |
| P ≠ NP | **open** |

## Build

Requires a Lean 4 toolchain (elan). From a checkout:

```
cd lean
lake build
```

Axiom audit — every theorem should report only `propext`, `Quot.sound`, or
`Classical.choice`; any `sorryAx` would mean a hole:

```
cd lean
lake env lean PVNP/Audit.lean
```

Representative output (the full list is in `PVNP/Audit.lean`):

```
'PVNP.P_subset_NP' depends on axioms: [propext, Quot.sound]
'PVNP.evenLen_inP' depends on axioms: [propext, Quot.sound]
'PVNP.InP_compl' depends on axioms: [propext, Quot.sound]
'PVNP.InP_subset_Sigma' depends on axioms: [propext, Quot.sound]
'PVNP.pi2_universal_of_circuits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PVNP.karp_lipton_of_verification' depends on axioms: [propext, Classical.choice, Quot.sound]
'PVNP.Absorbing.run_halt_state' depends on axioms: [propext]
'PVNP.PolyTimeWeak_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No theorem depends on `sorryAx` or on a user-declared axiom.

The Ladner lines are the padding fragment: a self-delimiting encoding of `x`
inside `{0,1}`, the reduction `SAT ≤p padded SAT`, and the hardness transfer.
The padded language is the hardness-carrying one, so it is NP-hard, not a
witness for Ladner; the non-completeness half needs the diagonalised padding and
is not formalised.

## Layout

```
notes/
  01-definitions.md      P, NP, reductions; what the formalisation covers
  02-barriers.md         relativisation, natural proofs, algebrisation
  03-state-of-play.md    known lower bounds, what would count, why an LLM cannot settle it
  05-conjecture-implications.md  which conjectures would settle P vs NP, and which only look like they would
  06-falsification-checklist.md  how to test a claimed proof, with the barrier statements
  07-claim-audit.md      three claimed resolutions checked against the source artifacts
  08-candidate-conjectures.md  an experiment: generate middle conjectures, try to kill them
  09-cross-field.md      the transfer filter, and six adjacent fields under survey
  10-2026-record.md      verified snapshot of what moved in 2026
  11-frontier-programmes.md  bounded arithmetic, meta-complexity, the algorithmic method
  12-experimental-search.md  counterexample hunts: one falsification, the rest survived
  13-deep-audits.md      line-by-line audits of recent papers
  14-swarm-batch.md      twenty concurrent audits, updated as they report
  15-famous-problems.md  landmark conjectures rather than recent preprints
  16-landmark-sweep.md   the sweep of named conjectures
  17-pvsnp-lean-audit.md the `pvsnp-lean` formalisation, audited
  18-swarm-round2.md     second swarm batch
  19-hadamard-frontier.md / 20-hadamard-reductions.md  the Hadamard frontier
  21-subexponential.md   factoring, DLP, lattices, partial key exposure
  22-p-n-p-claim-audits.md  fourteen claims and three failure modes
  23-model-degeneracy.md our own P/NP model was degenerate; the repair
  24-round-six-average-case.md  3-SAT local search, isogenies, ISD, MQ/XL
  25-cook-levin-tableau.md  the tableau equivalence; gate count and MachineToCircuit still open
lean/
  PVNP/Basic.lean        languages, PolyTime, MemP, MemNP, Reduces, NP-hard/complete
  PVNP/Arith.lean        the length arithmetic behind closure of NP under reduction
  PVNP/Results.lean      the theorems
  PVNP/Ladner.lean       padding fragment: padded SAT ∈ P ⟹ SAT ∈ P; NP-hardness transfer
  PVNP/Complexity.lean   explicit machine model, absorbing halts, P and NP
  PVNP/PH.lean           Σ/Π hierarchy and the P = NP collapse
  PVNP/CookLevin.lean    Cook–Levin fragment over the Tseitin encoding
  PVNP/ArithCircuit.lean arithmetic circuits, VP/VNP, closure, and the permanent verifier
  PVNP/PermVNP.lean      the permanent summation identity over characteristic zero
  PVNP/HittingSet.lean   the affine-orbit hitting-set notion and a verified F₃ instance
  PVNP/HittingSet2.lean  the bivariate F₃ instance: minimum hitting set is exactly 3
  PVNP/Khrapchenko.lean   the Mathlib-free Khrapchenko bound: parity needs n² leaves
  PVNP/ParityFormula.lean the matching construction: parity formula size is exactly n² at 2^k
  PVNP/Deutsch.lean       Deutsch's one-query quantum vs two-query classical separation
  PVNP/BernsteinVazirani.lean  the n=2 BV separation: one quantum query vs two classical
  PVNP/DeutschJozsa.lean  the n=2 Deutsch-Jozsa separation with the full distribution
  PVNP/HiddenShift.lean   the Z₂² bent-function hidden-shift separation
  PVNP/Grover4.lean       Grover at N=4: one exact query vs three deterministic (exactly-one)
  PVNP/DJBounded.lean     DJ n=2 bounded-error optima: 1/4 at two queries, 1/2 worst-case at one
  PVNP/CookLevinNet.lean Cook–Levin over netlists: joint reduction and MachineToCircuitNet
  PVNP/CookLevinLang.lean Cook–Levin at the language level: InNP L → ∃ cnf, L x ↔ SAT (cnf x)
  PVNP/Resolution.lean   resolution refutations, soundness, completeness, PHP_2, DPLL extraction
  PVNP/MCSP.lean         MCSP over formulas: definition, codec, verifier, conditional InNP
  PVNP/MCSPDAG.lean      MCSP over netlists, with MCSP → MCSPDAG and a refuted converse
  PVNP/MCSPLocal.lean    MCSP with local-consistency witnesses; InNP on a bounded-window checker
  PVNP/MCSPLocalMachine.lean two verified Machine 2 pieces and the exact remaining obligation
  PVNP/CleanRun.lean      clean-run machines (semantic blankness), && composition, and its non-vacuity witness
  PVNP/CleanRunWhen.lean  guard-relative clean runs and the conditional composition
  PVNP/MCSPLocalClean.lean MCSP reassembly from clean-run engines
  PVNP/MCSPLenOK.lean     the lenOK machine: phases and one halving sweep
  PVNP/RestOKParse.lean   restOK parse layer, two machines, and the exact local-check split
  PVNP/LocalCheckMachine.lean seek/compare/erase phases and the named local-check obligation
  PVNP/GateMachine.lean   counter/rewind toolkit and a complete clean-run unary comparator
  PVNP/GateParse.lean     tape stack, tokenisation, parser agreement, and the token-scan reduction
  PVNP/GateScan.lean      bit-per-slot arity encoding and the proved token-scan verdict
  PVNP/GateDecode.lean    the instance decoder with an exact run and `decInst` correspondence
  PVNP/GateTag.lean       the tag-reading scan machine with exact per-token cycles
  PVNP/GateCount.lean     the gate-count emission pass over the token region
  PVNP/TermCount.lean     the term-delimited gate counter, with the full C-induction
  PVNP/GateInp.lean       saturating head rewind and the lockstep index/n comparator
  PVNP/GatePass.lean      the index pass: allInpOK over the token list
  PVNP/GateBudget.lean    the budget comparator: countGate ≤ s
  PVNP/GateRewind.lean    length measurement and saturating head rewind primitives
  PVNP/GateOffset.lean    the absolute tape-0 offset emitter
  PVNP/GateBudgetMarked.lean  the marked-layout budget and the complete tape-0 rewind leg
  PVNP/GateDecomp.lean    the G1/G2/G3 decomposition and the three-phase assembly
  PVNP/GateBudgetPhase.lean the G2 phase obligation and the conditional assembly
  PVNP/GateG3Phase.lean   the conditional G3 phase, term delimiter, and the unsoundness obstruction
  PVNP/GateValidate.lean  the ValidTokens core and the named G1/G2/G3 phase targets
  PVNP/GateG1.lean        the exact G1 semantics, fuel/depth theory, and permissive counterexamples
  PVNP/GateG1Machine.lean the proven G1 decision algorithm and the verified header phase
  PVNP/GateG1Parse.lean   the G1 parse phase realized on tape, with the simulation theorem
  PVNP/GateG1Handoff.lean the header-to-parse handoff and the composite G1 machine
  PVNP/GateG1Clean.lean   the parse residual characterization and the proved all-false sweep
  PVNP/LocalGateMachine.lean doubling, a constructor-level gate evaluator, and the loop invariant
  PVNP/LocalMulMachine.lean  general fixed-numeral multiplier, increment, and unary append
  PVNP/MulVariable.lean   the variable unary product with an exact loop time
  PVNP/PowMachine.lean    the 2^n unary emitter and the vacuity of PowBoundExists
  PVNP/Avoid.lean        finite range avoidance, pigeonhole, and the JK/RW statements
  PVNP/CircuitDAG.lean   fanout netlists and a faithful P/poly, with PFormula ⊆ PPoly
  PVNP/KarpLiptonDAG.lean  Karp–Lipton over the faithful P/poly
  PVNP/PPTapeCircuit.lean the compute-circuit: P ⊆ P/poly in circuit form for Machine 1
  PVNP/PPTwoTapeCircuit.lean the two-tape compute-circuit, with an explicit polynomial gate bound
  PVNP/CNFBound.lean     gate-list length and CNF size bounds; conditional Karp capstone
  PVNP/CNFSerial.lean    prefix-free CNF serialisation and a verified emitter machine
  PVNP/CNFSel.lean       the selector-clause machine for the orCNF guard layer
  PVNP/CNFBig.lean       the Θ(B²) big-clause emitter for orCNF's selector layer
  PVNP/CNFFrame.lean     the framed big-clause machine: encCNF [bigLits B]
  PVNP/CNFDisjunct.lean   the per-disjunct orCNF guard driver, with membership in orCNF
  PVNP/CNFGuard.lean      the exact orCNF clause-set algebra and selector freshness
  PVNP/CNFIndex.lean      the CNF list indexer with an exact linear extraction
  PVNP/CNFPin.lean        the pinInputs emitter and the clause-block splice
  PVNP/CNFOr.lean         the outer orCNF emitter: big clause plus all guard blocks
  PVNP/CNFBigPrefix.lean  the fenced big-clause emitter's exact run (first-halt open)
  PVNP/CNFWitnessDecomp.lean  witnessLenCNF = orCNF of the per-disjunct witness CNFs
  PVNP/KarpLipton.lean   P/poly, the KL reduction, the isolated verification step
  PVNP/Degeneracy.lean   the old model's collapse, machine-checked
  PVNP/Tableau.lean      the Cook–Levin tableau: equivalence proved, with an explicit O(T³) gate bound
  PVNP/Audit.lean        axiom audit
```

## The short version of the state of play

- SAT is NP-complete, so P = NP iff SAT ∈ P.
- Any proof of P = NP must be a lower bound against every polynomial-time
  machine. Any proof of P ≠ NP must produce a polynomial-time algorithm for an
  NP-hard language.
- Relativisation (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich
  1997), and algebrisation (Aaronson–Wigderson 2008) each rule out a large
  family of techniques, and each was built by attacking the escape from the
  previous one.
- The best explicit general-circuit lower bound is linear in the input size.
  P ≠ NP needs superpolynomial. The gap between the two is the problem.
- The *algebraic* analogue, VP vs VNP, was claimed settled on 2026-11-23
  (Anthropic, Lean-formalised, no human referee, and explicitly not a result
  about P vs NP). See `notes/03-state-of-play.md`.

See `notes/` for statements and proof sketches.
