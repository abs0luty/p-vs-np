# 59 — Deutsch–Jozsa for n = 2, with the full distribution

`PVNP/DeutschJozsa.lean` (563 lines, standalone over ℚ(√2)): the 3-qubit Deutsch–Jozsa circuit is
computed exactly, and the classical bound is exactly three queries.

## The circuit

`circuit f = HIn (oracle f (HAn (HIn |00,1⟩)))` — Hadamards on the two input qubits and the ancilla,
one oracle application, then Hadamards on the inputs. The closed form is

```
circuit_amp : amplitude of |x,y⟩ = ±(1/(4√2)) · walsh f x,   walsh f x = Σ_x' (-1)^{f x' + x·x'}
circuit_re_zero : every amplitude has rational part 0 (a pure √2 multiple)
circuit_prob    : P(x) = (walsh f x).re² / 16
```

`circuit_re_zero` discharges the probability-extraction caveat rather than assuming it: on these
amplitudes `a² + 2b²` is the exact squared modulus.

## The distribution

```
dj_constant_zero      : constant ⇒ P(00) = 1
dj_constant_nonzero   : constant ⇒ P(x) = 0 for x ≠ 0
dj_balanced_zero      : balanced ⇒ P(00) = 0
dj_balanced_nonzero_total : balanced ⇒ P(01) + P(10) + P(11) = 1
dj_balanced_deterministic : for n = 2 a single nonzero string gets probability 1
dj_outcome_iff        : under the promise, P(00) = 1 ↔ f is constant
```

## The classical bound

A decision tree over the four points whose leaves classify constant/balanced. The adversary
(`exists_balanced_two_false`) shows that any two queried points admit a balanced function false at both,
so depth ≤ 2 cannot decide; `djTree` (query three points, accept iff all answers agree) decides in depth
3:

```
classical_three_needed : Correct → 3 ≤ depth
classical_three_suffice / classical_exactly_three
dj_separation : one oracle call; the constant/balanced distributions above; 3 ≤ depth for every
  correct tree; a depth-3 tree exists
```

So quantum is 1 query with certainty and classical is exactly 3 — the smallest instance of DJ's
asymptotically exponential separation (the gap here is constant, 1 versus 3), with the bounded-error
collapse (from [note 57](57-quantum-query-targets.md)) available as future work.

Footprints: standard kernel axioms; `djTree_correct`/`djTree_depth` are `[propext]`; no `sorryAx`, no
`native_decide`. Main build: 158 jobs.
