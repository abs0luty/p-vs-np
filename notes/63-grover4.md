# 63 — Grover at N = 4, exactly

`PVNP/Grover4.lean` (561 lines, standalone over ℚ): the smallest exact Grover, under the promise "0 or
exactly one marked".

## One exact iteration

`State4 = Fin 4 → Rat`, uniform `ψ` with amplitude 1/2, phase oracle `phaseOracle t`, and diffusion
`diffuse v x = (1/2)·Σ_y v y − v x` (two quarters, the inversion about the mean).

```
grover_exact : groverIteration t = basis t          (for every t)
grover_success / grover_orthogonal / grover_normalized
grover_one_query : one syntactic oracle use (pre = ψ, post = diffuse)
```

## Classical bounds

Deterministic trees over the promise, with leaves `Option (Fin 4)`:

```
fullTree_correct / fullTree_queries = 4          four queries suffice
classical_lower : Correct t → 4 ≤ queries t      adversary: all-false vs the unqueried marked point
                                               agree on the whole path but have different answers
classical_exact_four
```

One-query randomized bound, on the uniform prior over the five instances: every deterministic
one-query algorithm errs on at least three of them (`errTotal_ge_three`), i.e. average error ≥ 3/5,
and `errTotal_ge_half` states the weaker `5 ≤ 2·errTotal`. `bestRule` attains exactly 3/5
(`one_query_optimum`), so the exact optimum is pinned. The randomized corollary (no one-query
randomized algorithm beats error 1/2) follows by the finite-mixture step, which is stated as a residual
rather than formalised as a probability space.

## Separation

```
grover4_separation : one exact quantum query ∧ |t⟩ with probability 1 ∧
  4 queries sufficient and necessary ∧ the one-query classical error bound
grover4_query_gap : 1 < 4
```

Footprints: standard kernel axioms; `fullTree_correct`/`fullTree_queries` are `[propext]`; no
`sorryAx`, no `native_decide`. Main build: 164 jobs.
