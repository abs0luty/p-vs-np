# 65 — The parity upper bound: exact minimum at powers of two

`PVNP/ParityFormula.lean` (422 lines) constructs parity formulas matching Khrapchenko's bound, closing
the one-sidedness of [note 60](60-khrapchenko.md).

## The construction

For `n > 0`, split `n = ⌈n/2⌉ + ⌊n/2⌋` and build

```
parity n = (p_a ∧ ¬ p_b) ∨ (¬ p_a ∧ p_b)
```

with the two subformulas reindexed into `Fin n` (`Formula.map`, embedding maps) and the negations
costing 0 leaves. `parityFormula : (n : Nat) → 0 < n → Formula n`, by well-founded recursion. (A total
version is impossible: `Formula 0` is uninhabited, since there is no `var` over `Fin 0` — proved in
scratch during the round.)

## Results

```
eval_parityFormula        : eval (parityFormula n) x = parity n x
leaves_two_mul            : L(2j)   = 4·L(j)
leaves_two_mul_add_one    : L(2j+1) = 2·(L(j+1) + L(j))
leaves_parityFormula_pow  : L(2^k) = (2^k)²
leaves_parityFormula_closed : k ≤ 2^ℓ → L(2^ℓ + k) = 2^ℓ·(2^ℓ + 3k)   (Yablonskii's closed form)
leaves_parityFormula_le   : 8·L(n) ≤ 9·n²                              (the 9/8 bound, integer form)
```

and the exact minimum:

```
parity_exact_min_pow : (∃ φ : Formula (2^k), eval φ = parity ∧ leaves φ = (2^k)²)
                     ∧ (∀ φ, eval φ = parity → (2^k)² ≤ leaves φ)
```

The first conjunct is the construction, the second is `Khrapchenko.parity_lower_bound`. So at powers of
two the parity formula size is exactly `n²` — both directions in one Mathlib-free development, which
the external formalisations surveyed in [note 48](48-khrapchenko-artifacts.md) do not have together.

Footprints `[propext, Quot.sound]`; no `sorryAx`. Note 60's "no upper bound" caveat is now closed.
Main build: 168 jobs.
