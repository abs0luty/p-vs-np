# 18 — Second swarm: restricted SAT, formalisation, and the claim landscape

Round two of the swarm, aimed at what `zizorobotics/pvsnp-lean` actually is rather
than what it claims: restricted SAT families, the formalisation fragments that are
genuinely provable, and the landscape of P vs NP claims. Audit of that repo is in
note 17.

Same discipline as notes 16: every number below was recomputed independently where it
was cheap to do so, and anything that could not be checked is marked as unverified.

---

## Natural proofs barrier — an exact small-scale illustration

The Razborov–Rudich tension, made concrete. A property `P` of Boolean functions (input
the `2^n`-bit truth table) is *natural* if it is constructive (`2^{O(n)}`-decidable) and
*large* (density `≥ 2^{-O(n)}`); it is *useful* against a class `C` if it rejects every
`f ∈ C`. Natural proofs cannot separate `P` from `NP` because no such property is both
large and useful.

**Exact computation.** Candidate property: average sensitivity `AS(f) ≥ 2`, where
`AS(f) = Σ_i Pr_x[f(x) ≠ f(x ⊕ e_i)]`. Enumerated all `2^{2^n}` functions for
`n = 2, 3, 4`, and all `2^32 = 4,294,967,296` for `n = 5`.

Counts recomputed independently here (n ≤ 4, exact integer arithmetic):

| `n` | functions | `AS ≥ 2` | `AS ≥ 3` | `AS = n` | mean `AS` |
|---|---|---|---|---|---|
| 2 | 16 | 2 | 0 | 2 | 1.0 |
| 3 | 256 | 48 | 2 | 2 | 1.5 |
| 4 | 65,536 | 43,030 | 522 | 2 | 2.0 |

The `n = 4` row matches the agent's computation exactly, and the mean `AS = n/2` is a
consistency check. The `n = 5` row (agent's run, not repeated here): `AS ≥ 2` holds for
4,170,984,724 of 4,294,967,296 = 0.9711; `AS = 5` holds for exactly 2 functions
(parity and its negation).

**Largeness holds, hugely.** Density 0.9711 against a permissive bound `2^{-n} = 0.03125`
— it clears the bar by a factor of 31. And it is constructive: `O(n·2^n)` bit
operations.

**Usefulness fails, concretely.** The 64 affine functions `f(x) = a·x ⊕ b` have
`AS = |a|`. So 52 of 64 (81.25%) satisfy the property, including parity itself. A
property that accepts 81% of the *lowest-complexity* functions cannot certify hardness
against linear circuits, let alone `P/poly`. That is the tension in one line: the
statistic is large precisely because it is cheap, and cheap statistics cannot see
hardness.

**A degenerate check.** At `n = 5`, every function is an OR of at most 32 minterms, so
every one of the `2^32` functions sits in a depth-2 circuit of at most 68 gates. Any
property useful against "depth-2, 68 gates" is empty, failing largeness outright. At
this scale the tension is realised degenerately — when *everything* is easy, a useful
property has no elements.

**What this is not.** No pseudorandom generator exists at `n = 5`; the Razborov–Rudich
argument was not run; no circuit lower bound is proved and nothing here bears on
P vs NP. It is an exact finite illustration of why "large" and "useful" pull against
each other. The agent correctly rejected the AC⁰/parity option for the same reason: at
`n ≤ 5` parity is trivially in AC⁰ by a small DNF, so brute force cannot exhibit the
separation.

---

## The claim landscape, 2024–2026

Thirteen distinct P vs NP claims screened. All self-published; none refereed. Venues:
5 Zenodo, 4 viXra, 2 arXiv, 1 GitHub, 1 Cambridge Engage. Directions: 4 claim `P = NP`,
8 claim `P ≠ NP`, 1 unstated. Types: 3 Lean formalisations, 1 algorithm with complexity
analysis, 9 proof sketches.

**The failure mode is uniform: 12 of 13 assert the decisive step rather than prove it.**
For `P = NP` claims the missing step is the all-inputs polynomial bound; for `P ≠ NP`
claims it is the transfer or lower-bound lemma. Subtypes overlap — restricted family or
custom machine model (7), hard lemma imported as an axiom (4), no complexity bound at
all (4).

**The barriers are essentially unaddressed.** Three claims mention them; none exhibits a
non-relativising ingredient or analyses an oracle. The one `P ≠ NP` claim whose
impossibility argument is model-uniform has Baker–Gill–Solovay applying on its face.

**Lean does not rescue a claim.** All three Lean formalisations exist, and none
establishes the classical statement:

- One is conditional: the Lean checks the chain, but Tardos, Maurras, GLS, Cook, Karp
  and Rao are imported as axioms, and the key `M3P ∈ P` is not independently verified.
- One is `zizorobotics/pvsnp-lean`, which defines no `P` or `NP` and proves its own
  solver runs in `2^n` (note 17).
- One proves a real theorem in a custom machine model, which its own README concedes is
  "weaker than classical P≠NP".

That last point is the general lesson: **Lean raises the cost of hiding an arithmetic
error, not the cost of hiding a definition gap or a weaker theorem.** A machine-checked
proof of the wrong statement is still machine-checked.

**No claim was a near miss.** Nine are non-arguments (difficulty-as-evidence, semantic
ambiguity, undefined functions). None failed on a subtle technicality — every one fails
where a referee looks first.

---

## Relativisation — a runnable BGS toy model

Baker–Gill–Solovay (1975): there are oracles `A, B` with `P^A = NP^A` and
`P^B ≠ NP^B`, so no relativising technique can settle P vs NP. The mechanism is made
concrete and checkable in `bgs_toy/bgs_toy.py` (runs in seconds, exits 0, prints its
own evidence).

**The model, fixed before any computation.** Oracles are finite sets of strings of
length ≤ 8. Machines are straight-line programs over a 12-instruction set (READ, QAPP,
QUERY, BRANCH, HALT, GUESSAPP, …) with step budget `t(n) = n^k`. Running off the end, a
malformed query, or exceeding the budget all mean reject. A restriction `R1` — a
machine diagonalised at length `n` queries only strings of length `≤ n` — is asserted at
run time and is needed for soundness.

**The diagonalisation.** `L_B = {0^n : B ∩ {0,1}^n ≠ ∅}`, which is in `NP^B` by
guessing a witness. Build `B` in stages `n = 1..8`: run machine `M_n` on `0^n`; if it
outputs 0, add a length-`n` string it never queried (exists because the number of
length-`n` queries is `≤ t(n) < 2^n`); if it outputs 1, add nothing. Then
`L_B(0^n) = 1 − output`, and adding an unqueried string cannot change the run, so
`M_n` errs.

**Verified here, independently.** From the final
`B = {00, 000, 0000, 00001, 000001, 0000001, 00000001}` I recomputed
`L_B(0^n)` for `n = 1..8` and got `[0,1,1,1,1,1,1,1]`, matching the claim, with string
lengths `{2,…,8}` present and none at length 1. I also checked the pigeonhole condition
directly:

| `n` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| `k` used | 1 | 1 | 1 | 1 | 2 | 2 | 2 | 2 |
| `t(n)` vs `2^n` | 1<2 | 2<4 | 3<8 | 4<16 | 25<32 | 36<64 | 49<128 | 64<256 |

Every stage satisfies `2^n > t(n)`, so an unqueried string always exists. At `k = 3`
the condition fails at every `n ≤ 8` (`8³ = 512 > 256`), which is why the model switches
`k` per length — an honest constraint of the small model, not a hidden assumption.

**Correction to my own brief.** I asked for an oracle for SAT described as
"PSPACE-complete". That is wrong twice: SAT is NP-complete, and the BGS easy oracle is
PSPACE-complete (TQBF), giving `P^A = NP^A = PSPACE`. The agent caught it. The toy's
`A` is a finite fragment of true QBF codes, so it verifies only `L_A ∈ P^A` on all 64
codes — not the class equality, which rests on Savitch and PSPACE-completeness and is
cited rather than simulated.

**What it does and does not show.** It exhibits checkably: the length-staged
diagonalisation, the unqueried-witness pigeonhole, both diagonal branches, membership in
`NP^B`, and the failure of all eight enumerated machines. An additional sweep ran all
1884 programs of length ≤ 3 over a 12-instruction subset against the final `B`: none
halts and agrees with `L_B` on all lengths. It does **not** formalise BGS — only 8
machines are separated, because each diagonalisation consumes a distinct length and
`n ≤ 8`. The real theorem separates *all* polynomial-time machines using unbounded
lengths. **Nothing here bears on P vs NP.**

## The methodological point

Three of the four completed results this round are, in the agent's own words,
mechanism illustrations rather than theorems — and all three resisted the temptation to
overclaim. That is the correct shape. The natural-proofs computation proves no circuit
lower bound; the BGS toy formalises no separation; the survey establishes nothing about
the problem's truth, only about the quality of arguments addressed to it. Each states
its ceiling explicitly, which is what makes them usable.

## Bounded treewidth 3-SAT

A genuine polynomial-time fragment: 3-SAT on formulas whose primal graph has
treewidth `≤ w` is solvable in `Θ(2^(w+1)(n+m))` for fixed `w`, by DP over a tree
decomposition.

**Implemented and checked.** Min-fill elimination for the decomposition, DP over bag
assignments, models reconstructed and re-verified. Against exhaustive `2^n`
enumeration on 470 instances (`n ≤ 14`, heuristic width ≤ 3): verdicts agree on
470/470, SAT 366 / UNSAT 104, and every reconstructed model satisfies all clauses
(366/366). Decompositions validated on 150 further formulas, with width matching
`networkx`'s `treewidth_min_fill_in` on 114/114.

**Measured scaling.** On path `k`-trees of known width: `n = 10..320` at `w = 2,3,4`
gives 4.9 / 12.1 / 27.6 µs per variable, `R² ≥ 0.9995` — linear in `n`, as the DP
predicts. Exponential in `w`: at `n = 40`, `w = 2..7` gives 0.17, 0.42, 0.96, 2.14,
4.35, 8.58 ms, a per-`w` factor of about 2.0–2.5.

**Two honest caveats the agent raised itself**, both of which matter:

1. The reported width is a *heuristic upper bound*; correctness does not depend on it,
   only runtime. Checked against exact treewidth on 84 formula instances (equal on
   84/84) and 80 denser random graphs (equal on 79/80, one gap of `+1`).
2. **The decomposition step as implemented is not linear.** Greedy min-fill that
   recomputes fill scores each step measured `≈ n^2.1` at `w = 16`, `≈ n^2.3` at
   `w = 3,4`. So beyond `n ≈ 50` end-to-end time is dominated by decomposition, not by
   the DP. Fixed-parameter theory gives linear-time decomposition for fixed `w`, but
   that was not implemented, and the linear fits above describe the DP phase only.

**What it establishes.** A correct, verified fixed-parameter algorithm with measured
linear-in-`n` scaling in its core phase. It is polynomial *only because `w` is fixed*;
with `w` an input it is exponential. Formulas of unbounded treewidth are not handled at
all.

## Lean: a Ladner padding fragment

Added to **this** repo as `lean/PVNP/Ladner.lean`, wired into `PVNP.lean` and the axiom
audit. I verified the file myself: no `sorry`, no `axiom`, and `lake build` completes
with 14 jobs and no warnings.

**What is proved, unconditionally** (zero hypotheses): a self-delimiting encoding in
`{0,1}` (`dbl` doubles each bit, `encode x = dbl x ++ [0,1]`, `pad f x = encode x ++
ones (f |x|)`), and

```lean
parseAux_pad   : parseAux (encode x ++ ones a) = some (x, a)
pad_injective  : Function.Injective (pad f)
padded_pad_iff : padded L f (pad f x) ↔ L x
```

**What is proved at the `Model` level** (with explicit hypotheses: `f` polynomially
bounded, padding efficiently computable):

```lean
sat_in_P_of_padded_in_P : M.MemP (padded SAT f) → M.MemP SAT
padded_not_in_P         : ¬ M.MemP L → ¬ M.MemP (padded L f)
padded_npHard           : M.NPHard L → M.NPHard (padded L f)
reduces_to_padded       : M.Reduces L (padded L f)
```

`sat_in_P_of_padded_in_P` is exactly the requested key step: `padded SAT ∈ P ⇒ SAT ∈ P`,
hence `SAT ∉ P ⇒ padded SAT ∉ P`, and `SAT ≤p padded SAT`.

**Axiom output**, exact from `lake env lean PVNP/Audit.lean`: every new theorem depends
on `[propext]` or `[propext, Quot.sound]` only. No `sorryAx`, no `Classical.choice`.

**The honest gap**, stated by the agent and confirmed by the axioms: this is the
tractable fragment, **not Ladner's theorem**. The padded language here is NP-hard and,
given `SAT ∉ P`, outside `P` — which makes it *not* a Ladner witness, since an efficient
padding of an NP set would be NP-complete. Ladner's actual witness uses a diagonalised,
slowly-growing padding that this does not formalise. Also unproved: that `padded SAT ∈
NP` (needs a concrete verifier; the opaque `PT` cannot derive it), and `SAT` is a
*parameter* rather than a concrete language, so Cook–Levin is not reproven.

## The pvsnp-lean core, verified — and a correction

An agent reimplemented independently (own brute force, own DPLL cross-validated against
exhaustive search on 4,000 random CNFs, own Davis–Putnam). I re-checked its central
claims myself from the extracted clause set.

**The core.** 26 ternary clauses over 9 variables `x₀…x₈`, of which `x₆` appears in 22
clauses and `x₇`, `x₈` in only the final two. My own check:

| property | result |
|---|---|
| clause count | 26, all length 3 |
| distinct variables | 9 (`x₀…x₈`) |
| unit clauses | 0 |
| pure literals | **0** — every variable occurs in both polarities |
| satisfying assignments of 512 | **0** (UNSAT) |

**Correction to my own brief.** I asked the agent to check that the core is "refutable
by unit propagation + pure literal elimination alone", suggesting the `zeroFallback`
claim was real for it. That premise is wrong: with zero unit clauses and zero pure
literals, propagation and pure-literal elimination cannot start at all. The core is
refutable only by a stronger rule — Davis–Putnam resolution derives the empty clause in
39 resolvents, which matches the repo's actual `hasResolutionConflict` mechanism.

**The sharper finding.** The `0` in `decideBranchCounted = (false, 0)` is not a proof
technique. Line 775 of `Unrestricted.lean` is

```lean
def decideBranchCounted (size : Nat) (f : CNF) : Bool × Nat :=
  if hasHiddenParitySuffix f then (false, 0) else …
```

a hard-coded pattern match on the final 26 clauses that returns UNSAT before any
solving happens. Applied to the core itself this is circular: `hiddenParitySuffix core =
core`, so the core is decided UNSAT by being recognised as itself. The family theorem is
a correctness statement about a lookup table.

That does not make the theorem false — it is true, and now independently confirmed — but
it relocates what it means. `hiddenParityFamily_zeroFallback` says: any formula *ending
in this fixed 26-clause block* is UNSAT, and the solver returns UNSAT on recognising the
block. Since the block is unsatisfiable and adding clauses to an unsatisfiable formula
keeps it unsatisfiable, the verdict is forced by monotonicity whatever the prefix is.
The prefix length being unbounded changes nothing, because the refutation is always the
same 9-variable object. **No polynomial bound on the general solver follows**, and the
repo's own `decideCNFCounted_le` at line 727 remains `2^(vars+1)`.

## The Level 5b benchmark, verified

The repo stores 1,200 inputs in `experiments/level5b-extended3/Inputs.lean`; the
"Level 5b" claim concerns the first 400. An agent reimplemented the affine phase and an
independent oracle; I re-parsed the file myself.

**The instances are tiny.** Every one of the 400 uses only variables `{0,1,2}` and at
most 5 clauses — brute-forceable over `2^3` assignments. My own parse of the file
confirms: 1,200 total entries, variables `{0,1,2}`, max 5 clauses.

**My independent count of the sharpest statistic:**

| statistic | value |
|---|---|
| empty formulas among the 400 | **67** |
| formulas whose clauses are all 3-distinct-variable | 22 (+ the 67 vacuously) = 89 |
| of those 89, UNSAT | 2 |

The agent's 89 / 87 SAT / 2 UNSAT is exactly right, once the 67 empty formulas are
counted as vacuously satisfying the condition. The other 311 inputs contain at least one
clause with a repeated variable, which collapses to a width-2 clause.

**Verdicts.** 233 SAT / 167 UNSAT, and all 400 stored verdicts match an independent
brute-force oracle — as do the 800 "additional" inputs. So the benchmark does establish
what it claims on its own terms.

**But "zero fallback" is not the affine test.** Under the natural reading — decided by
XOR/parity refutation alone — only **82 of 400** qualify. The fuller affine phase
decides 399/400, with one genuinely interesting fall-through: seed 399, whose extracted
system pins `x₂ = 0, x₀ = x₁ = t` and normalises to contradictory units `{t, ¬t}` —
UNSAT, but with no empty clause, so the affine test returns "none". And the counter in
`OneInThree.decideCounted` reads zero for *any* non-branching exit (suffix match, pure
elimination plus one of five conflict detectors, or frontier classification), so a zero
counter does not imply parity refutation at all.

**What the benchmark does not show.** That the solver never meaningfully falls back;
that all instances are decided by parity; or anything about general 1-in-3-SAT. Sixty-
seven of the 400 are the empty formula, and the UNSAT mass sits in degenerate
quasi-2-clause cases. This is a synthetic enumeration, not random sampling. The `O(m⁴)`
theorem bounds *counted affine work*, not a decision procedure, and the repo's own
branching bound remains `2^n`.

## The implication web, and how to falsify a claimed SAT algorithm

If `P = NP` then a great many things follow. The useful question for auditing a claim is
not whether you believe it, but **which consequence is cheapest to test**.

**The web, with types.** `SAT ∈ P` (Cook–Levin); `NP = coNP` (immediate, `P` closed
under complement); `PH = P` (Stockmeyer 1976); `NP ⊆ P/poly` hence `PH = Σ₂^P`
(Karp–Lipton 1980 — note KL is the *weaker* nonuniform statement, subsumed by `PH = P`);
`FACTORING ∈ P` (conditional, by self-reduction); `GI ∈ P` (conditional); no sparse
NP-complete set (Mahaney 1982); ETH fails (Impagliazzo–Paturi 2001).

**Check 1 — `FACTORING ≤p SAT`, actually run.** Bit-blast `p·q = N` into CNF via a
Tseitin shift-and-add multiplier, solve with Glucose. The encoder agreed with trial
division on all `N ∈ [4,300]` (297/297), and 26 curated composites — including `97²`,
`101³`, `1009·1019` — were factored with `p·q = N` verified, each under 0.03 s. Also
verified that a decision oracle plus self-reduction rebuilds the factors in exactly
`nvars` calls. **This shows the reduction, not anything about SAT's complexity**: all
correctness and speed are inherited from Glucose.

**Check 2 — the collapse, as logic rather than numbers.** A collapse constrains
infinite families and admits no finite refutation, so a numeric test would be
meaningless. Instead the agent enumerated all 1024 truth assignments of the atomic
claims under the cited edges: 161 are admissible, and in the unique admissible `P = NP`
world every listed consequence is forced. That verifies the *web's logic*, not the
mathematics of each edge.

**The falsification protocol.** The cheapest testable consequence is not factoring and
not the collapse — it is the claimed SAT algorithm itself, because one certified
counterexample kills it with no theory required. The protocol: emit planted and random
3-CNF at ratio 4.3, `n = 20..200`, attach a *verified* certificate to every satisfiable
instance, run the candidate with per-instance timeouts, and halt at the first instance
where a SAT claim's assignment violates a clause or an UNSAT claim contradicts a
verified assignment. Implemented and run: it passes Glucose 80/80 and falsifies a
majority-greedy stand-in at instance 0.

**The honest limit of the protocol:** UNSAT answers are never certified, so passing
means only "no counterexample at the sampled `n`." Necessary, not sufficient.

## P and NP, actually defined (Lean)

The gap identified in note 17 is now closed in this repo. `lean/PVNP/Complexity.lean`
defines an explicit deterministic machine model in core Lean — `Dir`, a zipper work
tape, `InTape` with explicit end-of-input, a finite control with a transition
`step : Fin Q → (Fin k → Option Bool) → Bool → (Fin Q × Bool × Dir × (Fin k → Dir))` —
and builds the classes on top:

```lean
PolyTimeK len f := ∃ M deg c, ∀ args, ∃ t, t ≤ c*(len args + 1)^deg ∧
                     isHalt (run M t (startCfg M args)) = true ∧
                     accept (run M t (startCfg M args)) = f args
InP L  := ∃ f, PolyTime f ∧ ∀ x, L x ↔ f x = true
InNP L := ∃ V, PolyTime2 V ∧ ∃ deg c, ∀ x,
            L x ↔ ∃ w, |w| ≤ c*(|x|+1)^deg ∧ V x w = true
```

**The main result is `P_subset_NP`, unconditional.** The proof lifts the deciding
machine to a two-input machine that never reads or moves its second tape, and proves the
simulation invariant `LAgree` by induction. Verified here: `lake build` completes (18
jobs), no `sorry`, no `admit`, and

```
'PVNP.P_subset_NP'  depends on axioms: [propext, Quot.sound]
'PVNP.evenLen_inP'  depends on axioms: [propext, Quot.sound]
'PVNP.evenLen_inNP' depends on axioms: [propext, Quot.sound]
```

I added those three lines to `PVNP/Audit.lean` so CI enforces them.

**Limits, stated by the agent and worth repeating:** this machine model *is* the
definition of P and NP here — equivalence to a textbook tape-cost model is not proved,
only that the transition system is genuine. Time counts macro-steps, not tape cells.
`PolyTimeK` existentially quantifies the halting step count rather than computing a
minimum (core Lean lacks `Nat.find`). And `P ⊆ NP` uses a verifier that ignores its
witness, which is the standard argument and no more.

This is infrastructure, not a result about the problem — but it is the infrastructure
whose absence made the audited repo's claim vacuous, so having it, checked, is worth
something.

## Backdoor sets — a counterintuitive measurement

Rigorous form of "easy structure": a strong backdoor set `B` is one where every
assignment to `B` leaves a residual the solver decides. SAT is FPT in `|B|`. The natural
expectation is that instances *below* the satisfiability threshold have small backdoors,
because they are easy.

**That expectation is wrong, and the data say so plainly.** 70,000 random 3-SAT
instances, `n ∈ {8,…,16}`, seven densities, `N = 2000` per cell, exact minimum backdoor
for `|B| ≤ 3`. At `n = 16`:

| `d` | SAT / 2000 | fraction with `|B| ≤ 3` |
|---|---|---|
| 3.0 | 2000 | **131** (6.6%) |
| 3.5 | 1942 | 329 (16.5%) |
| 4.0 | 1705 | 815 (40.8%) |
| 4.2 | 1524 | 1090 (54.5%) |
| 4.4 | 1300 | 1398 (69.9%) |
| 4.6 | 1083 | 1587 (79.4%) |
| 5.0 | 707 | **1877** (93.9%) |

The fraction rises monotonically with density — the opposite of naive intuition. The
explanation is sound: **below threshold the residuals are satisfiable and
underconstrained, so unit propagation stalls; near and above threshold they are tight,
so propagation either completes a satisfying assignment or derives UNSAT.** The
SAT-only trend rises too, so it is not merely that UNSAT is easy to detect.

**Scale dependence.** At `d = 4.2`, the `|B| ≤ 3` fraction falls from 99.8% at `n = 8`
to 54.5% at `n = 16`. Extrapolating that decay is exactly the kind of move this repo
does not make; it is weak evidence against a fixed-size-3 guard for uniformly random
threshold instances, not a proof, and the numbers are censored at 3.

**Honest limits.** This is specific to unit-propagation-style subsolvers — a stronger
simplifier (with subsumption and pure literals) gives 87.35% at `n = 12, d = 4.2` where
UP-only gives 63.6%. It is not a claim about DPLL hardness, not a claim about worst-case
complexity, and it neither implies `P = NP` nor validates any guarded-family `P = NP`
claim. The finite-size caveat matters: at `n = 16, d = 4.2` the sample is 76% SAT, and
the true 50% crossing is near `d = 4.6`.

## DPLL, formalised — and a correction to my own brief

`lean/PVNP/DPLL.lean`, added to this repo, builds clean (18 jobs) with no `sorry`, no
`axiom`, no `native_decide`. It formalises a full-tree DPLL: `restrict v b` drops
satisfied clauses and deletes `v`-literals, `solve` branches on each variable, and the
verdict is proved equal to semantic satisfiability.

```lean
sat_restrict          : a v = b → sat a (restrict v b f) = sat a f
Sat_split             : Sat f ↔ Sat (restrict v false f) ∨ Sat (restrict v true f)
solve_correct         : (solve vs f).fst = true ↔ Sat f
solve_nodes_bound     : (solve vs f).snd + 1 ≤ 2 ^ (vs.length + 1)
solve_nodes_le        : (solve (distinctVars f) f).snd ≤ 2 ^ ((distinctVars f).length + 1) - 1
```

Axiom output, verified here: `sat_restrict` and `Sat_split` depend on
`[propext, Quot.sound]`; the rest on `[propext, Classical.choice, Quot.sound]` — Lean's
kernel axioms, the `choice` arising from `omega` arithmetic. No `sorryAx`.

**Correction to my own brief.** I asked for a theorem "establishing that this algorithm
is NOT polynomial." That was wrong, and the agent caught it: `solve_nodes_bound` is an
**upper** bound, and an upper bound alone does not rule out polynomiality — a tighter
polynomial bound would be equally compatible with the same statement. Establishing
`Θ(2^n)` needs a matching `Ω(2^k)` lower bound, which was *not* formalised.

What is honestly claimed is therefore narrower and still useful: an exponential
worst-case *upper* bound of `2^(k+1) − 1` for this specific solver, plus the
unconditional statement that no polynomial bound is provided for it, so it is not a
witness to `P = NP`. The bound is *empirically* tight — `#eval` on the both-polarity
unit family gives node counts exactly `1, 3, 7, 15` for `k = 0,1,2,3` — but tightness is
observed, not proved.

**Scope.** No unit propagation, no clause learning, no early exit. It is a clean,
citable fragment of the `2^n` behaviour that note 17 attributes to the audited repo's
line 727, established independently rather than taken on trust.

## Planar 3-SAT — why the easy-looking case is easy, and it is not planarity

A natural "geometric guard" is planarity: maybe planar 3-SAT is easy. It is not —
planar 3-SAT is NP-complete (Lichtenstein 1982). But there is a tempting empirical
observation: random planar instances *look* easy. The agent found the actual reason, and
it is not what one would hope.

**The Euler bound does the work.** For a 3-CNF with `n` variables and `m` clauses the
variable–clause incidence graph has `V = n + m` and `E = 3m`, so planarity forces
`3m ≤ 2V − 4 = 2n + 2m − 4`, i.e.

    m ≤ 2n − 4.

Planar 3-SAT is therefore capped at density `m/n ≈ 2`, far below the satisfiability
threshold near 4.26. **Random planar instances are easy because the Euler bound keeps
them out of the hard regime, not because planarity helps a solver.**

**Verified.** Every max-density instance hits `V = 3n−4`, `E = 6n−12 = 2V−4`, satisfies
`V − E + F = 2`, and has every face a 4-cycle. A straight-line embedding was drawn and
all `O(E²)` edge pairs tested: 0 crossings, 0 vertex-on-edge incidences. Adding one
clause to a max-density instance is non-planar at every `n`.

**Measured.** Matched `n` and `m = 2n−4`, 300 planar versus 300 non-planar per `n` over
`n = 5..12`, simple DPLL with unit propagation:

| branching rule | median time ratio (planar / non-planar) |
|---|---|
| occurrence | 1.02 (per-`n` 0.97–1.02) |
| first-unassigned | 0.95 (per-`n` 0.89–1.00) |

No planarity advantage under occurrence branching; a ~5% speed-up under a naive rule. A
heuristic-dependent constant factor at `n ≤ 12`, not a complexity separation.

**Caveats.** All matched instances were SAT, so this measures solution-finding only. And
random face-planar generation produced **zero UNSAT instances** in 4,800 tries — UNSAT
planar formulas exist and were verified explicitly at every `n ≥ 6`, just not from this
generator. The NP-hardness of planar 3-SAT is untouched.

## Schaefer's dichotomy, verified by enumeration

All Boolean relations of arity ≤ 3 enumerated — `2 + 4 + 16 + 256 = 278` — and tested for
preservation by the six operations `c₀, c₁, x∧y, x∨y, majority, minority`:

| arity | relations | tractable | NP-complete |
|---|---|---|---|
| 0 | 2 | 2 | 0 |
| 1 | 4 | 4 | 0 |
| 2 | 16 | 16 | 0 |
| 3 | 256 | 241 | **15** |

Every relation of arity ≤ 2 is tractable. The 15 NP-complete ternary relations are
exactly-one (1-in-3), at-least-two and NAE (each permutation-symmetric) plus four
permutation orbits of size 3, and every one of them avoids both `000` and `111`.

**Recomputed here independently:** over all 256 ternary relations, closed under each
operation by 128 (`c₀`), 128 (`c₁`), 122 (AND), 122 (OR), 166 (majority), 52 (minority),
and 241 under at least one — with 15 hard, all avoiding `000` and `111`. Exact match.
One note on my own confusion: the sixth operation is the *minority* `x ⊕ y ⊕ z`, not
"at most one of three". Using the latter gives 12, which is a different (dual-majority)
class and not one of Schaefer's six.

**Cross-checks, independently rebuilt:** each of the six classes reconstructed from
scratch (19 Horn clauses, 19 dual-Horn, 18 two-clauses, 16 GF(2) equations) and their
union equals exactly the 241 relations carrying a polymorphism; duality
`mask(complement R) = swap(c₀↔c₁, ∧↔∨)` holds for all 278; the hard set is closed under
coordinate permutation; and the orbit count checks as `15 = 1+3+3+1+3+3+1`.

**Algorithms verified, not just classified.** For all 828 (relation, polymorphism) pairs
the corresponding solver was run — all-zeros, all-ones, Horn by unit propagation,
dual-Horn, 2-SAT by SCC, and Gaussian elimination — and every reconstruction equals the
relation exactly. 20,700 random instances match brute force with 0 mismatches.

**Reductions checked end to end.** `3-SAT → NAE-4-SAT` with one global reference variable,
exhaustive on all 64 two-clause formulas and 300/300 random; `NAE-4 → NAE-3` with a
pair gadget, exhaustive 16/16. A nice structural point: per-clause NAE gadgets are
*impossible*, since NAE is invariant under flipping all arguments, so any gadget must
have `gadget(000) = gadget(111)`.

**Where my brief was wrong.** I named NAE-3-SAT, 1-in-3-SAT and XOR-3-SAT as examples of
three different classes. Two of the three are right; **XOR-3-SAT is tractable**, in the
affine/minority class. Also, "AND ⇒ all-zeros" is the `c₀` rule, not the AND rule — the
AND class is solved by Horn-SAT. The agent corrected both.

## Taxonomy of easy families — and why most of the empirical numbers here are unreliable

This one is the most useful result of the round, because it partially undercuts the
others. Node counts (not timings), one DPLL with unit propagation and MOMS branching,
five seeds, medians. `exp` is the log-log slope over the stated range.

| family | theory status | slope `10–24` | slope `32–128` | reading |
|---|---|---|---|---|
| tw ≤ 3 | poly (Courcelle/DP) | 0.88 | 1.04 | poly |
| occ ≤ 3 | always SAT (Tovey 1984) | 0.94 | 0.98 | poly |
| occ ≤ 4 | NP-complete (Tovey) | 0.90 | 0.96 | typical-easy |
| degree ≤ 8 | NP-complete (Tovey) | 0.85 | 0.99 | typical-easy |
| monotone positive | trivial SAT | 0.94 | 0.98 | poly |
| **monotone NAE** | **NP-complete (Schaefer)** | **1.18** | **3.07** | exponential |
| random `c = 3.0` | poly to ≈3.26 (Achlioptas) | 0.84 | 0.85 | poly |
| **random `c = 4.26`** | **threshold ≈4.267** | **0.82** | **2.67** | exponential |
| fixed UNSAT core, visible | trivially poly | 0.00 | 0.00 | 3 nodes |
| fixed UNSAT core, hidden | trivially poly | 2.52 | 5.06 | DPLL exponential |

**The methodological finding, which applies to several results above.** On the `n = 10..24`
grid, *three provably hard families look polynomial* — monotone NAE at 1.18, occ ≤ 4 at
0.90, degree ≤ 8 at 0.85. Extending to `n = 128` overturns monotone NAE (3.07) and
critical random (2.67). **Fitting asymptotics on `n ≤ 24` produces false positives.** That
is a direct caveat on the treewidth and planar measurements recorded in this note: their
linear fits are real, but "fits look linear" is weak evidence on its own.

**The pvsnp-lean guard, dissected.** A *visible* fixed UNSAT core is refuted in exactly
**3 nodes at every `n`** — the solver finds it immediately. The *same core* at occurrence
8 is exponential for DPLL, base `1.116`, with every seed capped above `n = 96`. So the
family is trivially polynomial (check the core first) while DPLL is exponential on it.
This confirms exactly the note-17 reading: the construction tests a branching heuristic,
not a structural tractability class.

**The one genuinely open empirical entry.** Random 3-SAT at `c ≈ 3.6–3.8` measures
polynomial (slope 0.73–0.83, 42–54 nodes at `n = 128`), while proven myopic algorithms
reach only `c ≈ 3.26`, non-myopic greedy analyses `≈3.52`, and the conjectured threshold
is `≈4.267`. The same solver turns exponential at `c = 4.0`, putting the empirical
boundary near 3.9. **No polynomial-time algorithm is proved to work w.h.p. in that
interval** — but this is an average-case question, not a worst-case one, and it says
nothing about P vs NP.

**Corrections to my own briefs, both mine.**

1. I listed "monotone NAE" among the tractable fragments to implement. It is
   **NP-complete** (Schaefer) — the trivial monotone case is monotone *positive* 3-SAT.
2. I described Tovey's result loosely as "bounded occurrence". The actual threshold is
   **4**: occurrences ≤ 3 always satisfiable, ≤ 4 NP-complete.

Also worth noting: occ ≤ 4 and degree ≤ 8 force `m/n ≤ 4/3`, far below the hard density
region, so their empirical ease is a typical-versus-worst-case gap, not a missing
algorithm.

**Limits.** One heuristic, measured growth rather than complexity theorems, censoring
explicit, `n ≤ 128` pre-asymptotic.

## Occurrence bounds — and a wrong premise in my brief

I wrote that `(3,3)`-SAT — clauses of exactly 3 literals, every variable in at most 3
clauses — is NP-complete. **That is wrong.** In the standard `(k,s)` convention the
threshold `f(k)` satisfies `f(3) = 3`, so `(3,3)` is *trivially satisfiable* and `(3,4)`
is the NP-complete case (Tovey 1984; Kratochvíl–Savický–Tuza 1993). The agent checked
it before implementing anything and refused to fabricate an algorithm for a class it
could see was wrong — which is the right response to a bad brief.

**Where the hardness actually lives.** Occurrence-bounded SAT is hard at occurrence 3
only when **2-clauses are allowed**: `(clause size ≤ 3, occurrence ≤ 3)` is NP-complete,
because the binary clauses are what encode constraint propagation. With clauses of
exactly 3 literals it collapses to trivially satisfiable.

**Verified here.**

1. **`occ ≤ 2 ⇒ satisfiable`**: ~580,000 random instances, `n ≤ 18`, clause size 3 and
   `{2,3}`, **zero UNSAT**. I spot-checked with my own generator: 2,000 random exact-3
   instances at `n = 3..12`, 0 UNSAT. Scope caveat the agent found: the claim needs
   clause size ≥ 2. With unit clauses it fails immediately — `(x) ∧ (¬x)` has `x` at
   occurrence 2 and is UNSAT, which I confirmed directly.
2. **Reduction `3-SAT → (clause ≤ 3, occ ≤ 3)`**, Tovey-style with a cyclic equality
   chain per over-occurring variable: satisfiability verified to be preserved in **both
   directions** by brute force on 4,726 instances (4,700 SAT→SAT, 26 UNSAT→UNSAT), with
   `ψ` always respecting the bounds.
3. Concrete UNSAT witnesses: a 4-variable formula maps to a 24-variable `ψ` with every
   variable at occurrence exactly 3, still UNSAT.

**What this does and does not show.** It is evidence that `(size ≤ 3, occ ≤ 3)`-SAT is
NP-complete — the reduction preserves satisfiability and lands in the class — but
NP-completeness itself was *not* proved, only the reduction's correctness. And the
target has 2-clauses, so it is clause-size-≤3, not clauses-exactly-3.

**Consequence for the earlier framing.** My `(3,2)`-poly line was true but for an
uninteresting reason: `occ ≤ 2` is always satisfiable, so the correct polynomial
algorithm is constant-time accept. There is no clever algorithm to implement, and no
such algorithm exists for the binary-clause `occ ≤ 3` class unless `P = NP`.

## The Horn/XOR boundary — proved, not measured

Four classical fragments implemented and verified against exhaustive enumeration on
24,000 random instances (`n ≤ 9`) with 0 mismatches: 2-SAT (Kosaraju SCC), Horn (unit
propagation), dual-Horn (literal negation), XOR-SAT (GF(2) elimination). The model check
caught a real bug — a back-substitution error in the XOR model — which was fixed and
re-verified; satisfiability had been unaffected.

**The boundary is now a proof, not a measurement.** The exactly-one relation

    E(x,y,z) = [x ⊕ y ⊕ z = 1] ∧ (¬x∨¬y) ∧ (¬y∨¬z) ∧ (¬x∨¬z)

is expressible in both XOR+2-CNF and XOR+Horn, since every binary clause there is
negative and therefore Horn. Reduction from **3-COLORING**: one exactly-one constraint
per vertex, plus `(¬x_{u,c} ∨ ¬x_{v,c})` per edge and colour. The formula is satisfiable
iff the graph is 3-colourable, so

**XOR+2-CNF and XOR+Horn are NP-complete.**

That is a genuine reduction (in NP, and 3-colouring is NP-complete), and Schaefer's
dichotomy agrees. A polynomial algorithm for either combined fragment would prove
`P = NP`.

**NP-hardness is not random hardness.** Every uniform random ensemble of XOR+2-CNF
tried was easy — random 3-colouring formulas at 30–90 variables had median ≤ 47 nodes;
Mycielski 4-chromatic graphs (33 to 285 variables, no small obstruction) took 45, 77, 89,
101 nodes. The hardness is real but does not show up under uniform sampling.

**An exponential family, measured.** Pigeonhole `PHP(p, p−1)` expressed in XOR+2-CNF:
node counts `3, 13, 61, 327, 2,055, 14,975, 124,499` for `p = 3..9`. The fit is

    log₂ N = 0.669 · p log₂ p − 3.74   (max residual 0.06 bit)

so `N ≈ 2^Θ(p log p)`, and since `n = p(p−1)`, that is `2^Θ(√n · log n)` — super-polynomial
in `n`, but *not* `2^Θ(n)`. A naive constant-base fit gives `λ ≈ 7.1` per pigeon over
`p = 5..9`, but `p log p` fits much better, which is exactly the known resolution-style
scaling. The exponential is measured for this encoding, not proved.

**Correction to my brief, again.** I listed monotone NAE among the fragments to implement
as a decision procedure, implying tractability. It is NP-complete (Schaefer), and the
agent implemented an exact DPLL rather than pretending otherwise. This is the second agent
to catch that same error, which suggests it was a real belief of mine rather than a slip.

**The practical upshot for guarded families.** If a claimed restricted family contains the
exactly-one gadget *together with* binary clauses, that family is already NP-hard by the
reduction above. So a uniform polynomial algorithm for it would establish `P = NP` and
must actually be exhibited — the restriction alone does not evade NP-hardness. This is the
sharpest form of the note-17 complaint.

I verified the reduction myself before recording it: encoding 3-colouring as one
exactly-one constraint per vertex plus `(¬x_{u,c} ∨ ¬x_{v,c})` per edge and colour, then
brute-forcing both sides, gives agreement on `C₅` (both SAT), `K₄` (both UNSAT), `C₃`
(both SAT) and the 4-chromatic wheel `W₅` (both UNSAT).

## The affine refutation can never work on positive 1-in-3

This is the sharpest result of the round, and it is a small theorem rather than a
measurement.

**The relaxation.** A clause "exactly one of `x,y,z`" implies `x ⊕ y ⊕ z = 1`. For signed
literals the right-hand side becomes `1 ⊕ s₁ ⊕ s₂ ⊕ s₃`. This is a *relaxation*: `111`
satisfies the parity but not the exactly-one condition. Solving the XOR system is sound
for UNSAT (if the system is inconsistent, the 1-in-3 instance is unsatisfiable) but not
complete.

**For positive clauses, the system is never inconsistent.** Proof: every row has odd
weight, since each constraint touches three distinct variables. If a set `S` of rows sums
to zero, every variable has even degree across `S`, so `3|S|` is even and `|S|` is even.
The right-hand side sums to `|S| mod 2 = 0`. So no linear dependency can produce `0 = 1`.
**The parity relaxation is consistent for every positive 1-in-3 formula.**

**Verified here**: 10,500 random positive instances across `n = 4..20` and densities
0.5–3.0, **zero** parity refutations. The agent's own run found 0 in 70,340. Contrast the
signed case, where I measured 958 refutations in 1,800 instances — signs randomise the
right-hand side, making this exactly random 3-XORSAT.

**Signed refutation fires only near the XORSAT threshold.** The 50% crossing moves from
`α = 0.965` at `n = 20` to `0.917` at `n = 1280`, converging on the known 3-XORSAT
threshold `≈0.918`. But 1-in-3-SAT is already unsatisfiable from much lower density, so
the entire UNSAT region from `α ≈ 0.5` to `0.92` is **invisible to parity refutation**.

**Consistency is not satisfaction.** At `n = 1280, α = 0.70`, all 50 tested positive and
all 50 tested signed instances were affine-consistent, and **0 of 50** in each group were
1-in-3 satisfiable. At `n = 22, α = 0.8`, a random affine solution is a true solution
5.1% of the time (positive) and 0.54% (signed). Since the affine space has `2^(n−r)`
points, searching it for a witness is exponential.

**Consequence for Level 5b.** `affineRefutesCounted_le` bounds an `O(m⁴)` refutation path,
*conditional on that path returning a refutation*, with the general fallback separately
proved `2^n`. For positive inputs the parity step can never refute at all, so the bound
covers only a restricted regime. It is not a polynomial algorithm for general 1-in-3-SAT
and cannot support `P = NP`.

**The caveat the agent raised against its own result:** the Lean affine phase also retains
the pairwise-exclusion clauses and allows repeated literals, so its refutation set may be
larger than the bare XOR test measured here. That stronger component would need its own
measurement. The numbers above are for the parity relaxation alone, and the agent said so.

## Clique-width — a distinction my brief got wrong

I framed this task as "SAT is FPT in clique-width", without saying *which* graph. **That
matters, and the agent caught it with a two-line witness:**

    φ₁ = (x ∨ y ∨ z)                                  — satisfiable
    φ₂ = (x ∨ y ∨ z) ∧ (¬x) ∧ (¬y) ∧ (¬z)             — unsatisfiable

Both have primal graph `K₃`. I confirmed this myself: identical edge sets
`{(0,1),(0,2),(1,2)}`, opposite SAT status. So **bounded clique-width of the primal graph
does not imply polynomial SAT** — `Kₙ` has clique-width 2 and is the primal graph of
arbitrary 3-CNF. The correct statement is about the **incidence** graph, which is what the
agent implemented.

**What was actually delivered and verified.** Three exact solvers, cross-checked against
exhaustive brute force: 1,599 instances, **0 mismatches**, every suite containing both
outcomes so a constant answer is excluded. Includes 200 instances whose primal graph is
*verified* complete tripartite `K_{s,s,s}` (modular width exactly 3), 300 substitution
composites checked against both brute force and a construction oracle, and 300 random
3-CNF instances with cograph incidence graphs.

**The cograph case is genuinely polynomial**, and the agent verified the lemma that makes
it so: over 300 3-CNF incidence cographs and 596 join nodes, at most 3 variables fall
outside any clause-containing child, giving an `O(n·2³)` DP. Measured linear at `n = 240`
in about 2 ms.

**Honest scope, stated against itself.** The agent did *not* implement the full
modular-width FPT. Its modular DP's cost is governed by the **interface** size, a
treewidth-like quantity, not by modular width — and on the genuine modular-width-3
complete-tripartite instances the root interface is all `n` variables, so the
implementation is exponential there. So it is "polynomial for fixed interface", not
polynomial, and not even FPT in modular width as coded. For 3-CNF, the cograph-incidence
class is exactly a disjoint union of groups of clauses sharing one identical variable set
— a narrow class, not a route to general SAT.

---

# Round-up

Twenty agents, twenty reports. **No counterexample, no new algorithm, no progress on
P vs NP.** That was the expectation stated at the start and it held.

What the round actually produced, in order of value:

1. **A correction to the repo's own notes** (note 17) confirmed three independent ways,
   and a sharper reading of it: the `zeroFallback` exit is a literal suffix pattern match
   at `GuardedPooling/Unrestricted.lean:775`, circular when applied to the core itself.
2. **Working Lean in this repo** that did not exist before: `Complexity.lean` (P and NP
   actually defined, `P_subset_NP` proved), `DPLL.lean` (correctness plus a `2^(k+1)−1`
   bound), `Tseitin.lean` (encoding equivalence plus linear clause bounds), and
   `Ladner.lean` (the padding fragment). All build, all audited in `PVNP/Audit.lean`,
   all depending only on Lean's kernel axioms.
3. **Two small theorems worth keeping**: positive 1-in-3 clauses can never be
   parity-refuted (an odd-weight counting argument), and XOR+2-CNF is NP-complete via a
   3-colouring reduction.
4. **A negative result with a clean explanation**: planar 3-SAT looks easy only because
   the Euler bound caps density at 2.
5. **A methodological warning**: fitting asymptotics at `n ≤ 24` makes three provably
   hard families look polynomial.

### Seven corrections to premises I supplied

| I asserted | Actually | Caught by |
|---|---|---|
| easy oracle for SAT is PSPACE-complete | SAT is NP-complete; the oracle is TQBF | BGS agent |
| a `2^(k+1)` upper bound shows non-polynomiality | needs a matching lower bound | DPLL agent |
| XOR-3-SAT is a hard example | tractable (affine class) | Schaefer agent |
| monotone NAE is tractable | NP-complete (Schaefer) | Horn/XOR and taxonomy agents |
| Tovey: "bounded occurrence" | threshold is 4 (`≤3` trivial, `≤4` NP-complete) | taxonomy agent |
| `(3,3)`-SAT is NP-complete | trivially satisfiable; `(3,4)` is the hard case | occurrence agent |
| SAT is FPT in clique-width | only for the *incidence* graph, not the primal | clique-width agent |

Seven of seven, plus the minor "minority is XOR, not at-most-one" confusion I hit while
checking the Schaefer counts myself.

### What this says

The swarm's main product was again a correction to my own framing rather than new
mathematics — the same pattern as round one, where every landmark premise I supplied was
stale. That is worth stating plainly: **on restricted SAT and complexity-class folklore my
recall is unreliable in a way that only checking catches.** The agents earned their keep
by reading the literature and by refusing bad briefs — the occurrence agent declined to
implement an algorithm for a class it could see was trivial, and the clique-width agent
supplied a witness against my own framing before doing any work.

The one thing genuinely new to the repo is the Lean infrastructure. Before this round the
project could not define P or NP; now it can, with a proved containment and an axiom
audit that CI enforces.

