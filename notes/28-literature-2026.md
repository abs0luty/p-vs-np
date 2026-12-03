# 28 — 2026 literature: verified targets and a negative MCSP finding

Compiled by a literature scout on 2026-12-03 and independently spot-checked here: all three ECCC
items below were fetched from source and their statements match. One scout error corrected.

## Verified results

**1. Breaking the parity barrier.**
Nikolai Chukhin, Xin Li, Ivan Mihajlin, Yan Zhong, *Breaking the Parity Barrier for Constant-Depth
Circuits*, ECCC TR26-248 (posted 2026-10-10; revision 2026-12-02). For every fixed `d ≥ 3`, any
depth-`d` AND/OR circuit computing the trilinear function
`Σ_{i,j} a_{i+j} x_i y_j mod 2` (`x,y ∈ {0,1}^n`, `a ∈ {0,1}^{2n−1}`) requires
`2^Ω((n log n)^{1/(d−1)})` gates; the same bound holds for the inverse trace `Tr(x⁻¹)` over `F_{2^n}`.
The revision adds stronger depth-3 bounds with restricted fan-in and improved average-case bounds.
This is the highest-profile 2026 result; it does not touch P vs NP.

**2. The best explicit general-circuit lower bound.**
Om Swostik Mishra, Rahul Santhanam, *An Explicit 4n − O(log n) Size Lower Bound against General
Boolean Circuits*, ECCC TR26-260 (original 2026-10-19; revision 2026-11-03; originally titled with
`3.5n − o(n)`). Over the `B₂` basis, an explicit function in `P` requires `4n − O(log n)` gates.
**Correction:** the scout reported 3.5n − o(n); the current revision is 4n − O(log n).

**3. An explicit polynomial-size hitting set.**
Vishwas Bhargava, Akash Sengupta, *Polynomial Identity Testing and Lower Bounds for Sparse Affine
Orbits*, ECCC TR26-283 (2026-10-28). Over characteristic zero there is an explicit hitting set of size
`O(n³s²d)` for affine orbits of `n`-variate degree-`d` `s`-sparse polynomials, plus explicit
degree-`d` polynomials with at least `C(n−1+d/3, n−1)` monomials in every affine coordinate system.

## Caution

The November 2026 `VP ≠ VNP` claims (Anthropic Lean-formalised; an OpenAI follow-up hours later) are
not refereed, and the formalisation risk is definition fidelity — that the Lean statement is Valiant's
conjecture. Do not build on them. See also [note 03](03-state-of-play.md).

## Negative finding on MCSP

None of the 2025–26 MCSP work surveyed (Goldberg–Kabanets ECCC TR25-070; Goldberg–Juvekar–Kabanets
TR26-091; Hirahara–Ilango 2025; SICOMP 54(4) 2025) supplies a new finite, polynomial-time-checkable
witness. That literature is structural/negative (Levin vs half-Levin). The local-consistency witness
developed here is not superseded.

## Ranked targets for this repository

1. **Gate elimination at `4n − O(log n)`.** Formalise the finite elimination recurrence, not the
   asymptotics: the core lemma is pure combinatorics on circuits with no Mathlib and no limits; base
   cases are checkable with the exact small-circuit machinery. This is the strongest non-barrier
   target in the field right now.
2. **Sparse affine orbit hitting set, `O(n³s²d)`.** An explicit finite construction over a field;
   fits the existing `VP`/`VNP` and permanent work; verifiable at small parameters. The algebraic twin
   of P vs NP.
3. **Trilinear depth-3 lower bound, statement + small-`n` exhaustive check.** The full proof needs
   Håstad's switching lemma plus the new restriction lemma — out of reach without Mathlib — but the
   statement and small cases are not.
4. **Average-case OV self-reduction at fixed `k`** (Dalirrooyfard–Lincoln–Saha–Vassilevska Williams,
   SODA 2025): the self-reduction is distribution-preserving and finite; feasible at fixed `k`.
