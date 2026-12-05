# 55 — Bernstein–Vazirani for two bits, formally

`PVNP/BernsteinVazirani.lean` (568 lines): an exact ℚ(√2) formalisation of the n = 2 Bernstein–Vazirani
separation.

## The circuit

`Q2 = ℚ(√2)` (same arithmetic as [note 54](54-deutsch-separation.md)); two-qubit states are
`Fin 4 → Q2`; `H2` is defined by the explicit formula `(1/2) Σ_y (−1)^{x·y} ψ(y)`; single-qubit
Hadamards are defined separately with `1/√2`, and `tensorCoeff_eq`, `Hq0_Hq1_basis`, `Hq0_Hq1_init`
prove the two agree on all basis states and on `|00⟩`. The phase oracle `oracle s` is exact.

```
bvState s = H2 (oracle s (H2 |00⟩))
bv_initial_uniform : after the first Hadamards, amplitudes are (1/2, 0)
bv_after_oracle_amplitudes : after the oracle, (±1/2, 0) with zero √2-part
bv_final : ∀ s x, final amplitude is 1 at x = enc s and 0 elsewhere
bv_deterministic / bv_prob_outcome : probability 1 on the secret
```

## The classical bound

Deterministic decision trees over queries `s · x`:

```
one_query_insufficient : for every query q and guess g, some secret s has g (s·q) ≠ s
no_correct_one_query   : no correct tree has depth ≤ 1
bvTree / bvTree_correct / bvTree_depth : an explicit depth-2 strategy
classical_exactly_two  : two queries suffice and are necessary
```

The lower bound is the adversary argument: one linear equation has a two-element fibre, and a guess
corresponding to one secret fails on the other.

## The separation

```
bv_separation : (∀ s, bvState s = basis (enc s)) ∧
  (∀ s, prob (bvState s) (enc s) = 1) ∧
  (∃ t, Tree.Correct t ∧ Tree.depth t = 2) ∧
  (∀ t, Tree.Correct t → 2 ≤ Tree.depth t)
```

This is a query-complexity separation: one quantum query recovers the secret with certainty, every
classical tree needs two — and since two classical queries are polynomial here, it is not itself an
oracle separating `P^A` from `BQP^A`. The superpolynomial language-level versions use recursive
Fourier sampling (see [note 53](53-p-vs-bqp-map.md)).

## Scope notes

`prob a+b√2 = a² + 2b²` is used only where the √2-part is zero (proved for every amplitude in this
circuit). The operator identity `H2 = Hq1 ∘ Hq0` for arbitrary states is not proved — only its
basis-state content, which the algorithm uses. `Q2` is not packaged as a ring instance. The classical
model is deterministic only; no randomized lower bound is claimed.

Footprints: standard kernel axioms; `one_query_insufficient` and `bvTree_correct` are axiom-free. No
`sorryAx`, no `native_decide`. Main build: 154 jobs.
