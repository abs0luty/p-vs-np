# 22 — Audits of claimed P vs NP results (round five)

Round five returned to auditing P vs NP claims, this time obtaining and reading the actual
code rather than the papers' summaries.

## arXiv:2606.03194 (Arthanari): "Lean 4 Machine-Verified Proof of P = NP"

**Verdict: axiom laundering.** The main theorem concludes a proposition that is itself
declared as an axiom. This is the clearest case yet of the failure mode these notes have been
tracking.

**Code obtained and read**: `github.com/TiruArt/Pedigree-Polytopes-Lean4`, HEAD `c50be42`
(2026-11-02). 215 `.lean` files, of which about 150 are dead code under `Backup/`.

### The axiom inventory

In the active P=NP file there are **19 `axiom` declarations**, 26 across the active tree. The
relevant ones:

```lean
axiom QuickProtocol (P : Type) : Prop
axiom PolynomialSeparationOracle (P : Type) : Prop
axiom PolynomialOptimisation (P : Type) : Prop
axiom FullDimensional (P : Type) : Prop
axiom RationalityGuaranteed (P : Type) : Prop
axiom HasInteriorPoint (P : Type) : Prop
axiom STSP_in_P : Prop
axiom P_equals_NP : Prop            -- ← the conclusion, assumed
axiom SAT_in_P : Prop
axiom tardos_strongly_polynomial
axiom maurras_separation
axiom gls_optimisation
axiom cook_np_completeness
axiom karp_stsp_np_complete
```

And the main theorem:

```lean
theorem p_equals_np (n : ℕ) (hn : 5 ≤ n) : P_equals_NP := by
  have h_full := convAn_full_dimensional n (by omega)
  ...
  exact cook_np_completeness (karp_stsp_np_complete h_stsp)
```

Every hypothesis is discharged from an axiom; the conclusion is an axiom-declared `Prop`.
**Nothing is proved.** "Zero sorries in the main chain" is true only because the chain is
axioms end to end.

### Nothing in the repository defines P, NP, or polynomial time

Grepping for `P_class`, `NP_class`, `TuringMachine`, `PolyTime` returns nothing. `P_equals_NP`
is an uninterpreted propositional constant, and `An n := Unit` is marked in the source as a
"placeholder". The paper's headline as printed, `theorem p_equals_np : P_class = NP_class`,
**does not exist in the code**.

The paper's claim of "six external results as axioms" also does not match its own inventory:
`rao_1976_theorem1` does not exist, and `yudin_nemirovski`, `gls_ellipsoid`, `yungls` — cited in
its §8 — are absent.

### The "proved" core is circular

The key lemma is

```lean
theorem sufficiency : MCFFeasible n k net X → ∃ wit : ConvexWitness n (k+1) X, True
```

but `MCFFeasible` has a field `conv_wit : ConvexWitness n k X` — the precondition already
assumes `X/k ∈ conv(P_k)`. Conversely `VN_MCF_assembly` constructs `MCFFeasible` *from* a
convex witness. Both directions are conditioned on the witness; no computable function decides
membership from `X` alone.

### And there is a published refutation of the underlying condition

M3P is Arthanari's own problem, not a standard one. Pedigrees are in bijection with Hamiltonian
cycles, so `conv(P_n)` is an affine image of the TSP polytope, whose separation problem is
NP-hard. Decisively:

> Ardekani & Arthanari, *"The multi-flow necessary condition for membership in the pedigree
> polytope is not sufficient — a counterexample"*, ACIIDS 2013, LNCS 7803, 409–419.

That is a counterexample to sufficiency of exactly the condition this paper claims, published
by his own student.

**What is established: nothing about P vs NP.** Only self-consistency identities between
convex-witness data and flow values, conditioned on the witness.

---

## The contrast worth drawing

This repo now has two Lean developments side by side:

| | Arthanari (arXiv:2606.03194) | Anthropic lattices (Nov 2026) |
|---|---|---|
| defines P, NP, or BQP? | **no** — `P_equals_NP` is an axiom | **yes** — 63 theorems of machine model |
| main conclusion | an axiom, restated | a real statement about a defined machine |
| axioms | 19 in the main file, including the goal | `propext`, `Classical.choice`, `Quot.sound` |
| independent kernel check | none | Comparator + `nanoda` |
| external results | asserted as axioms | cited results themselves formalised |

That table is the practical answer to "does a Lean proof settle it?" — **it depends entirely on
what is axiomatised.** A machine-checked proof of an axiom is machine-checked and worthless.

---

## arXiv:2508.13166 (Lee): the correct kind of defect, and a correction to our own screen

**Verdict: invalid at a specific, quotable step — not "the bound is asserted".** Our earlier
screen said "polynomial bound asserted, not derived." That was **imprecise**, and the deeper
audit corrects it.

**Main theorem, verbatim** (§2.6, p.14):

> "Theorem 1 (Main Result: P = NP). For every language L in the complexity class NP, there
> exists a deterministic algorithm that decides L in polynomial time. Consequently, P=NP."

**The bound is genuinely derived.** Lemma 7 (§5.2, p.33) gives `|V| = O(p(n)²)`,
`|E| = O(p(n)³)` by an explicit counting argument — at fixed tape index and tier there are at
most `(|Q||Γ|)²` local configurations, and out-degree is bounded by `h`. That is a real
derivation, not an assertion.

**But it bounds the wrong object.** The counting is over the union of *local configuration
tuples* — a quotient — not over the certificate-consistent walks the theorem needs.

**The defect, precisely located.** The certificate `Y` is a string of length `m`, so there are
`|Σ|^m` of them. `GetFloorNextEdges` (§8.2) enumerates, at each certificate cell, "all
`s' ∈ Σ`" independently, and Sublemma 4 (p.69) says each edge is consistent with "some
certificate string of length `m`" — quantified **per edge**. Lemma 27's soundness proof
(p.69–70) then infers:

> "Since IsAcceptedOnFootmarks() only explores edges ... consistent with the verifier's
> transition rules, this leads to a contradiction."

and concludes the walk is "realizable by a valid certificate `Y`" (p.70). **Simultaneous
satisfiability — one shared assignment to all `m` cells, the `|Σ|^m` object — is never shown.**
`∃Y` per edge is not one `Y` for the walk.

The brute-force version makes the missing object explicit: Lemma 30 (App. B.2) copies, per
branch, "a copy of S with the element S'[i'] set…" — `2^m` surfaces. The polynomial algorithm
**deletes the surface and keeps the merged graph**, and its verifier (Lemma 21) is proved only
to decide *graph reachability*, never certificate consistency.

**The paper concedes it.** Remark 20 (p.45): survival "provides a necessary but insufficient
condition for feasibility." Corollary 1 (§2.5) is explicitly conditional: "If the
FeasibleGraphTrim() procedure correctly removes all inconsistent edges … then …" — the premise
is the unproven part.

**What does check out.** The complexity arithmetic composes: `T_f = O(p⁷ log p)`,
`T_v = O(w²h⁴ T_f)`, total `O(w⁴h⁸ T_f) = O(p¹⁹ log p) ⊂ O(p²⁰)`. A minor slack in §2.1.6
(`O(p¹⁸ t(n))` with only `t(n) < O(p³)` gives `p²¹`, not `p²⁰`) still leaves it polynomial. And
no barrier is contradicted: Theorems 1 and 4 are upper bounds, so the lower-bound barriers don't
apply, and non-relativisation is expected of any genuine argument, not evidence for one.

**Status: unproven at Lemma 27, not demonstrably false.** No explicit input was constructed on
which the algorithm errs, so "unsound as written at that step" is the precise claim. That is the
honest ceiling of a static audit.

## The contrast worth drawing
