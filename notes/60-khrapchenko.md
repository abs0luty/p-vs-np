# 60 — Khrapchenko's bound, Mathlib-free

`PVNP/Khrapchenko.lean` (974 lines) proves the quadratic lower bound for parity over fanout-free De
Morgan formulas — the first genuine circuit/formula lower bound in the repository.

## Setup

`Formula n` is a tree (`var i | neg | and | or`), hence fanout-free by construction. `leaves` counts
variable occurrences/literals: `var = 1`, `and`/`or` sum, `neg` adds 0 (a negated literal is still one
leaf) — Khrapchenko's leaf measure. The edge count is

```
edges A B = Σ_a [A a] · Σ_j [B (flipAt j a)]
```

the number of ordered distance-one pairs between the sets `A` and `B` (each such pair has a unique
differing coordinate, so the `(a,j)` sum is a bijection).

## The core inequality

```
khrap_pos : (∀ x, A x → φ.eval x = true) → (∀ x, B x → φ.eval x = false) →
  edges A B * edges A B ≤ φ.leaves * card A * card B
khrap_neg : the same with the polarities of A and B swapped
```

proved together by mutual structural induction, carrying both polarities so the `neg` case descends with
the polarity flipped (no edge-symmetry lemma needed). The induction uses edge-count additivity over
disjoint splits, Var-case bounds via flip-invariance and a `countP_unique` collapse, and the
Cauchy–Schwarz step `khrap_arith : u² ≤ L₁Pm₁ → v² ≤ L₂Pm₂ → (u+v)² ≤ (L₁+L₂)P(m₁+m₂)` built from
scratch over `Nat` (`amgm`, `fourXY`).

## Parity

```
edges_parity : edges (parity = 1) (parity = 0) = (n+1) * card (parity = 1)
card_parT_pow / card_parF_pow : each parity fibre of Assign (n+1) has 2^n elements
parity_lower_bound : (∀ x, φ.eval x = parity n x) → n * n ≤ φ.leaves
leaves_ge_n : the linear milestone, proved independently
```

Everything is `Nat`-only (squared/integer form, no division). Footprints `[propext, Quot.sound]`; no
`set_option`, `sorry`, `axiom`, or `native_decide`.

## Honest gaps

* **[Closed]** The matching construction now exists: [note 65](65-parity-upper.md) builds parity
  formulas with `L(2^k) = (2^k)²`, proves the closed form `2^ℓ(2^ℓ+3k)` and the `9/8` bound, and
  combines with `parity_lower_bound` into `parity_exact_min_pow`. The lower bound is no longer
  one-sided.
* `edges` is the `(a,j)` double sum; its equality with an explicit filtered pair list is argued in the
  docstring, not stated separately.

Main build: 160 jobs.
