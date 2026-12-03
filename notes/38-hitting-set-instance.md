# 38 — A small affine-orbit hitting set, and a correction to the task's definition

`PVNP/HittingSet.lean` (506 lines) formalises the affine-orbit hitting-set notion over `F₃` and proves
one tiny instance exactly. It also caught an error in my brief.

## The definition I gave was unsatisfiable

I asked for: every polynomial in the family "has some affine image that vanishes at some `h ∈ H`". That
is the negation of the hitting-set condition, and it is impossible — the nonzero constant `1` is in the
family and every invertible affine image of it is `1` everywhere. Formalised as
`no_vanishing_orbit_hitting` and `not_exists_vanishing_orbit_hitting`.

The meaningful notion is non-vanishing: every **nonzero** polynomial in the family has, for every
invertible affine map, some point of `H` where the image does not vanish. That is
`IsAffineOrbitHittingSet`, which is what the literature's `O(n³s²d)` result is about.

## The verified instance (`n = 1`, `d = 1`, `s ≤ 2`, `p = 3`)

The development builds `F₃` arithmetic, monomials and polynomials as lists with `degree`/`sparsity`/
`eval`, the nine affine maps of `F₃` (with invertibility), and the expanded `affineImage`. The
correspondence `affineImage_eval_agree_decide` certifies the expansion really is substitution. The
complete family (43 polynomials: 1 + 6 + 36) is enumerated, with `poly_mem_of_reasonable` proving every
degree ≤ 1, sparsity ≤ 2 univariate polynomial occurs in it.

```
hitset_two_decide     : hitsetOK [0,1] = true              (43 polys × 9 maps × 3 points, kernel decide)
hittingSet_pair       : ∀ p ∈ family, nonzero, ∀ invertible A, ∃ x ∈ {0,1}, (p∘A)(x) ≠ 0
hitset_empty_fails    : hitsetOK [] = false
hitset_singletons_fail: no singleton hits
```

So the minimum hitting set here has exactly size 2, and `{0,1}` achieves it. Footprints: the `decide`
checks depend on **no** axioms; the lifted Prop statement on `[propext, Quot.sound]`. No `native_decide`,
no `sorryAx`.

## What this is not

This is the notion and one instance, not the `O(n³s²d)` theorem. `affineImage` is specialised to `n = 1`,
and the finite check scales like `(p(d+1))^s · |affine maps| · |H|`, infeasible beyond tiny parameters.
The general result needs the explicit construction, its size argument, characteristic-zero reasoning
(i.e. a real algebra hierarchy), and general-`n` substitution. Recorded plainly in the file.

Main build: 132 jobs.
