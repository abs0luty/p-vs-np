# 54 — Deutsch's separation, formally

`PVNP/Deutsch.lean` (449 lines, no imports, no Mathlib) proves the smallest exact quantum-over-classical
query separation.

## The field and the circuit

`Q2 = ℚ(√2)` as pairs `⟨a,b⟩` meaning `a + b√2`, with `mul ⟨a,b⟩ ⟨c,d⟩ = ⟨ac+2bd, ad+bc⟩`; the
commutative-ring laws are proved individually (there is no algebra hierarchy in core Lean), and
`√2 · (1/√2) = 1` is proved for the concrete element used. States are `QState` (one qubit) and `State2`
(two qubits) with explicit amplitudes.

```
initial_after_hadamard : HH |01⟩ = (1/2, −1/2, 1/2, −1/2)   exactly
finalState f = H1 (oracle f (HH |01⟩))
deutsch_quantum_correct : ∀ f, probFirst (answer f) (finalState f) = 1
```

so one oracle call decides `f 0 ⊕ f 1` with certainty. `OneOracleCall` states the single syntactic
oracle use, and `finalState_one_query` proves it.

## The classical bound

`DTree` (leaf/query), `DTree.eval`, `DTree.queries`, `DTree.correct`:

```
DTree.classical_lower : DTree.correct t → 2 ≤ DTree.queries t
```

by the depth-≤1 case analysis: a one-query tree sees `f b` at one point and must choose an answer
independently of the other, which the two functions differing only there separate.

## The separation

```
deutsch_separation : OneOracleCall finalState ∧
  (∀ f, probFirst (answer f) (finalState f) = 1) ∧
  (∀ t, DTree.correct t → 2 ≤ DTree.queries t)
deutsch_query_gap : (1 : Nat) < 2
```

The separation is a *query-complexity* statement: the promise problem is decided by a deterministic
two-query algorithm, so it lies in `P^A` as well as `BQP^A`. It is a finite analogue of a quantum
advantage, **not** an oracle separating those classes; the language-level separations behind the
`P = BQP` barrier are Simon's problem and Bernstein–Vazirani's recursive Fourier sampling, where the
advantage is superpolynomial (see [note 53](53-p-vs-bqp-map.md)). The audit caught an earlier version of
this paragraph overreaching; the file's prose is corrected.

## Honest scope notes

`prob ⟨a,b⟩ = a² + 2b²` is the squared modulus only when `a·b = 0` — true for every amplitude in this
circuit (each is rational or a pure multiple of `√2`), and the docstring states the restriction. No
general inverse cancellation is proved; nothing in the separation depends on it.

Footprints: the standard kernel axioms `propext`, `Quot.sound`, `Classical.choice`; no `sorryAx`, no
`native_decide`. Main build: 152 jobs.
