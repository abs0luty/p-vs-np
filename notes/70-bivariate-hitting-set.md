# 70 — The bivariate affine-orbit hitting set: minimum 3

`PVNP/HittingSet2.lean` (707 lines) extends the F₃ PIT instance to two variables: every nonzero
bivariate polynomial of degree ≤ 1 and sparsity ≤ 2 has an affine image nonzero somewhere on a
3-point set, and no 2-point set suffices.

## Setup

Points `F₃²`, affine maps `x ↦ Ax + b` with `det A ≠ 0` — all 432 invertible affine maps are enumerated
and every affine map is covered (`A_mem2`), with the counts `|GL(2,F₃)| = 48` and `432 = 48·9` proved.
Polynomials: 91 reasonable cases (1 constant + 9 monomials + 81 pairs), completeness
`poly_mem_of_reasonable2`. The expanded affine image is certified correct by the exhaustive
`monomImage2_eval_agree_decide` lifted through additivity to `affineImage2_eval_agree` — so the orbit
computation is not assumed.

## Results

```
hitTriple = {(0,0), (1,0), (0,1)}
hittingSet2_triple : IsAffineOrbitHittingSet2 hitTriple
no_smaller_hittingSet : H.length ≤ 2 → ¬ IsAffineOrbitHittingSet2 H
min_hitting_set_is_three : the above two
```

The non-vanishing notion is again the meaningful one (the "vanishing" reading is impossible, as in
[note 38](38-hitting-set-instance.md)). Minimality is a kernel `decide` over all 91 candidates of size
≤ 2; an independent Python enumeration found the same minimum 3 with exactly 72 hitting triples (all
non-collinear ones). Structurally: for nonzero linear `p` the invertible orbit is all nonzero affine
linear forms, whose zero sets are lines, so a set hits them iff it is not contained in a line — over
F₃ the minimum is `n+1 = 3`, mirroring the univariate minimum `2 = 1+1`.

## Honest scope

This validates the notion and a concrete exact optimum at `n=2, d=1, s=2, p=3`, comfortably inside the
`O(n³s²d)` shape (here `n³s²d = 32`). It does not formalise the general theorem, characteristic zero,
or the abstract `minimum = n+1` for all `n`. Every declaration in the file is proved; footprints are
`[propext]`/`[propext, Quot.sound]`/`[propext, Classical.choice, Quot.sound]`, and the kernel `decide`
checks depend on no axioms — no `sorryAx`.

Main build: 176 jobs (Audit included).
