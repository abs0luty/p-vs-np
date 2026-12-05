# 63 — Grover at N = 4, exactly — restated after audit

`PVNP/Grover4.lean` (679 lines, standalone over ℚ): the smallest exact Grover. The first version paired
two different promises; the audit caught it and the restatement now keeps one promise per pairing.

## The quantum side (exactly-one promise)

`State4 = Fin 4 → ℚ`, uniform `ψ`, phase oracle `phaseOracle t`, diffusion
`diffuse v x = (1/2)·Σ_y v y − v x`:

```
grover_exact : groverIteration t = basis t          (for every marked t)
grover_success / grover_one_query
```

## Two promises, stated separately

* **Exactly one marked** (`exactlyOne f := markCount f = 1`). This is the separation:
  ```
  grover4_separation : one oracle call ∧ groverIteration t = |t⟩ ∧ P(t) = 1 ∧
    (∃ correct depth-3 tree) ∧ (∀ correct trees, 3 ≤ depth)
  grover4_query_gap : 1 < 3
  ```
  Three queries suffice (`exactlyOneTree`: query 0,1,2 — the fourth point is forced); the adversary
  shows two queries cannot (a depth-≤2 run misses two points `u, v`, and the oracles marking them
  agree on the run but answer differently).
* **At most one marked** (`atMostOne f := markCount f ≤ 1`), kept separate and NOT paired with
  `groverIteration` (which has no input for the all-unmarked oracle): four queries suffice
  (`fullTree`) and are necessary (`classical_atMostOne_lower`); a single quantum query cannot detect
  the zero case at N=4 — stated in the header, not formalised.

## Depth, not node count

A `DTree.depth` (root-to-leaf) with `path_length_le_depth : (path f).length ≤ depth` replaces the
former total-node count, so both lower bounds are genuine depth statements. The one-query randomized
optimum on the zero-or-one prior (3 errors of 5) remains in its own section, fully proved for
deterministic trees; the mixture corollary is a stated residual.

Footprints: standard kernel axioms; the explicit trees are `[propext]`; no `sorryAx`, no
`native_decide`. Main build: 174 jobs (Audit included).
