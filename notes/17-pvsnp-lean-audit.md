# 17 — Audit: `zizorobotics/pvsnp-lean`

Audited 2026-11-30 against the protocol in note 06. Source: GitHub
`zizorobotics/pvsnp-lean`, 29 Lean files, Lean 4.31.0, no mathlib dependency,
Apache-2.0. The README links a Zenodo preprint, *A Proposed Proof of P = NP via
Unified Algebraic Contraction*, 30 Nov 2026, DOI 10.5281/zenodo.24666864.

**Method.** Cloned read-only to a scratch directory and audited by reading and
grepping. I did **not** build it: `lake build` executes the repository's own
`lakefile` machinery, and running an external repo's build was not authorised here.
Everything below is therefore a source-level audit. The build status is unverified by
me; the repo's own release notes claim it builds.

## What the formalisation actually proves

There is no `sorry` and no `axiom` in the development. That is a real and uncommon
piece of hygiene, and it means the Lean content can be taken at face value. So the
entire question is *what is stated*, not whether it is proved.

**There is no definition of `P`, of `NP`, of a complexity class, of a Turing machine,
or of polynomial time anywhere in the repository.** Grepping for
`class P`, `def NP`, `ComplexityClass`, `IsPolynomial`, `PolyTime`, `TuringMachine`
over all 29 files returns nothing. Consequently there is no theorem whose statement
is `P = NP`, and none from which `P = NP` could be derived without adding definitions
that are not present.

What is formalised is a SAT solver together with correctness lemmas:

- `CNF.modelCheck_exact` — the model checker agrees with the semantic `Models` relation;
- `Unrestricted.sat_split` — the branching rule is sound and complete;
- `decideCNFCounted_result` — the counted solver returns the same verdict as the
  uncounted one;
- various family-specific exactness results in `Family.lean`, `Partial.lean`,
  `OneInThree.lean`.

These are ordinary, correct formalisation work. None of them bears on `P` versus `NP`.

## The decisive finding

The repository proves, about its own general decision procedure, that it is
exponential. `GuardedPooling/Unrestricted.lean:727`:

```lean
theorem decideCNFCounted_le (f : CNF) :
    (decideCNFCounted f).2 ≤
      (2 ^ ((Frontier.vars f).eraseDups.length + 1) - 1) *
        (1 + (2 * (Frontier.vars f).eraseDups.length + 4) * f.length)
```

The counter is bounded by `2^(vars + 1)` times a linear term. This is the
**unconditional** bound on the general solver, proved in the repo, with no hypothesis
attached. It is a `2^n` bound, which is exactly what a `P = NP` claim must refute.

So the headline claim is contradicted by the development's own strongest general
theorem. Whatever the polynomial bounds elsewhere establish, they cannot establish
polynomial time for the procedure this theorem bounds.

The branching structure explains it: `searchCounted` recurses on
`restrict x false` and `restrict x true` for every variable, so the recursion tree is
the full binary tree over the variable set. That is DPLL without clause learning, and
its worst case is `2^n` by construction.

## Why the polynomial bounds are conditional

The strongest "polynomial" statement, `Unrestricted.lean:905`,
`dimacsResolutionRefutation_counted`, has this hypothesis:

```lean
(refuted : hasResolutionConflict (eliminatePure f) = true)
```

The bound applies only when pure-literal elimination already exposes a resolution
conflict, and the conclusion includes `(decideBranchCounted ...).2 = 0` — the fallback
counter is zero, meaning the solver never branched. Reinstating that literally: *if
the solver decides the formula without searching, then the work is polynomial.* That
is true, and it is a statement about the easy cases, not about all inputs. If the
formula is not refutable by pure elimination, the run falls through to
`decideCNFCounted`, whose bound is the `2^n` above.

## Why the "unbounded hidden-parity family" is not evidence

`Unrestricted.lean:795`:

```lean
theorem hiddenParityFamily_zeroFallback (size base : Nat) (initial : CNF) :
    decideBranchCounted size (initial ++ hiddenParityTail base) = (false, 0) ∧
    (decide size (initial ++ hiddenParityTail base)).result = false
```

The quantified object is `initial ++ hiddenParityTail base` — an **arbitrary prefix**
concatenated with a **fixed tail**. The tail contains `hiddenParityCore`, a fixed
26-clause contradiction, and `hiddenParityCore_refuted` establishes it is
resolution-refutable. So every instance in the family is unsatisfiable *because it
contains a fixed unsatisfiable subformula*, independently of the prefix, and the
solver's speed comes from recognising that subformula.

This is a correct theorem about a family of instances that all share one constant
UNSAT core. Deciding such a family is easy for reasons that have nothing to do with
general 3-SAT: the hardness that makes SAT interesting is absent by construction.
"Unbounded" here means the *prefix length* is unbounded, not the difficulty.

## The Level 5b bound

The README's `O(m^4)` figure comes from `OneInThree.affineRefutesCounted_le`
(`OneInThree.lean:143`) and covers *counted affine-refutation work* — parity scans and
metered Gaussian elimination — not a full decision procedure. The README is candid
about this: "The SAT witness checks, canonicalization, residual construction, and full
execution-level bit costs require additional accounting" and "An all-input polynomial
runtime theorem for the complete solver requires a proof covering every execution
path."

The 400-input benchmark is consistent with that: 400 passing inputs with zero fallback
is a test suite, not a theorem, and the README says so.

## Trust assumptions

Three uses of `native_decide`, which introduces `Lean.ofReduceBool` rather than
relying on the kernel alone:

- `experiments/level5b-extended3/VerifyNone.lean:8,12` — re-checks 1,200 stored inputs.
  Legitimate use: finite test data.
- `Unrestricted.lean:478` — `hiddenParityCore_refuted`, used by
  `hiddenParityFamily_zeroFallback`. A small fixed computation, so low risk, but it
  does mean the headline family theorem carries a compiler-trust assumption that the
  rest of the development does not.

## The paper's own words

The Zenodo preprint (17 pages, MD5 `6f0486e9fa11e84d5774543879972f53`, matching the
published checksum) was audited separately. It settles the question, because the
author states the gap himself. Quotes below are verbatim from the PDF.

**What is actually proved.** The paper contains exactly one displayed theorem (p. 9,
§10.5):

> "Theorem. Membership in the specified guarded 3-SAT family, and satisfiability of
> every member, are decidable in polynomial time.
> The theorem holds for arbitrarily large members of the guarded family. The full
> written proof appears in [R4]."

Quantified over *a specified family*, not over 3-SAT — and the proof is deferred to
`[R4]`, a supplement marked "will be published separately."

**What the title claims.** The "Principal result" (p. 1) is a different statement:

> "On an unbounded hidden-parity 3-SAT family, the solver decides every instance in
> polynomial worst-case time by recognising a fixed contradictory suffix."

Again family-quantified. *Nowhere in the body is `P = NP` stated as a theorem.* The
title and abstract say "thereby proving P = NP"; the mathematics does not.

**The crux, conceded in the paper.** On why the budget argument fails in general
(§7):

> "In unrestricted branching on x, a clause containing neither x nor its negation can
> survive in both children. The same budget argument therefore needs a separate
> justification for unrestricted inputs."

And on what is excluded from the accounting (§10.7):

> "Exact branching and the individual operation bit costs are expressly excluded"

That is the same gap the Lean code shows structurally: the bound holds on paths that
avoid branching, and branching is where the `2^n` bound lives.

**The empirical claims are self-reported.** The 75 benchmarks are checked by Lean only
against *archived expected answers*; as the paper says, it "does not independently
rerun those 75 historical solver instances." The 1,049 / 300 / 320 comparison counts
are "reported by the development agent, not independently replayed in this revision."

**The author's own assessment.** Confirming the verdict independently of the code:

> "The present development establishes polynomial computational bounds for specified
> unbounded restricted families… with the unrestricted runtime requirement still open."

> "Universal decision correctness therefore does not establish unrestricted polynomial
> tractability."

> "These 75 benchmark results alone do not establish a polynomial worst-case runtime
> for unrestricted 3-SAT."

So the paper is not dishonest — it is candid in the body and inaccurate in the title.
An auditor could not ask for a clearer concession than "the same budget argument
therefore needs a separate justification for unrestricted inputs."

## Verdict

**This is not a proof of `P = NP`, and the repository does not contain one.** More
sharply, the repository contains the theorem that refutes its own headline: its
general solver is proved to run in `2^n`.

The formalisation itself appears honest and competent — no `sorry`, no `axiom`,
correctness lemmas that are true — and the author's abstract is partly candid, listing
the general case as "the remaining mathematical goal". The overclaim is in the title
and the framing, not in the Lean.

Nothing here trips the three barriers (relativisation, natural proofs, algebrisation),
because no general polynomial-time algorithm is claimed for all inputs. There is
nothing for a barrier to block.

## What a `P = NP` proof would require

For contrast, since this is the gap the work does not close:

1. **Definitions.** `P` and `NP` as complexity classes over a machine model, with the
   Cook–Levin reduction. Lean 4 has no standard library for this; building it is a
   prerequisite, not a formality.
2. **A decision procedure with a proven bound on every execution path**, not only on
   paths that avoid branching. The conditional hypothesis in
   `dimacsResolutionRefutation_counted` is precisely the gap.
3. **A bound in the input length**, with a bit-level cost model, proved for the
   complete procedure including witness checking and canonicalisation.
4. **Soundness and completeness for all CNF**, which `decideCNFCounted_result` gives
   — that part is done and is the one piece of the required chain the repo has.

Item 2 is where this development stops, and it stops there because the general
procedure it formalises is the exponential one.

## Note on engagement

The right response is not dismissal. The correctness lemmas here are reusable, the
`2^n` bound is a clean statement of why naive DPLL is not enough, and the conditional
polynomial results describe a real phenomenon — instances whose difficulty collapses
under preprocessing. What they do not do is decide `P` versus `NP`, and a repository
that says so in its title while proving the opposite in `Unrestricted.lean:727` is
worth correcting rather than refuting.

## Re-audit, 2026-12-02 (HEAD `b97c975`)

The repository description now reads "One Guarded NP Family Verified - 75/75 SAT PASS", and the
tree moved on 30 Nov. A re-audit at HEAD finds nothing moved in the proofs.

* `git diff --stat da4f759 b97c975 -- GuardedPooling/` is empty. `c2063a6` reverted the bulky
  Extended3 copy; `b97c975` re-added a thin importer of the root solver. Still 29 Lean files.
* **"75/75 SAT PASS"** is
  `Historical.all_agreed : agreed records = 75 ∧ records.length = 75 := by decide`, where `records`
  is a hardcoded `List` of `⟨name, fresh, expectedSat, reportedSat⟩`. It proves that 75 stored
  verdict pairs agree with themselves. The executable prints, verbatim: "Archive records checked;
  solver cases were not replayed." The solver is never run on those instances.
* **"One Guarded NP Family"** is `GuardedPooling/Family.lean:385` `unbounded`, a genuine theorem
  about a recognisable grid family, not about all 3-SAT and not an NP-hardness result.
* No `P`, `NP`, `PolyTime`, `TuringMachine` or `ComplexityClass` definition exists (grep across all
  Lean files returns nothing). The `zeroFallback` premises remain; the unconditional general bound
  is still `decideCNFCounted_le` at `2^{vars+1}`.
* Tokens: 0 `axiom`, 0 `sorry`, 3 `native_decide`. `all_agreed` has no axioms; the zeroFallback
  theorems carry the `native_decide` certificate flagged above.

The verdict of the original audit stands verbatim. The overclaim lives in the repository
description and README, not in the Lean.
