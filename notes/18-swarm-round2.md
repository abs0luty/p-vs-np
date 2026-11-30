# 18 — Second swarm: restricted SAT, formalisation, and the claim landscape

Round two of the swarm, aimed at what `zizorobotics/pvsnp-lean` actually is rather
than what it claims: restricted SAT families, the formalisation fragments that are
genuinely provable, and the landscape of P vs NP claims. Audit of that repo is in
note 17.

Same discipline as notes 16: every number below was recomputed independently where it
was cheap to do so, and anything that could not be checked is marked as unverified.

---

## Natural proofs barrier — an exact small-scale illustration

The Razborov–Rudich tension, made concrete. A property `P` of Boolean functions (input
the `2^n`-bit truth table) is *natural* if it is constructive (`2^{O(n)}`-decidable) and
*large* (density `≥ 2^{-O(n)}`); it is *useful* against a class `C` if it rejects every
`f ∈ C`. Natural proofs cannot separate `P` from `NP` because no such property is both
large and useful.

**Exact computation.** Candidate property: average sensitivity `AS(f) ≥ 2`, where
`AS(f) = Σ_i Pr_x[f(x) ≠ f(x ⊕ e_i)]`. Enumerated all `2^{2^n}` functions for
`n = 2, 3, 4`, and all `2^32 = 4,294,967,296` for `n = 5`.

Counts recomputed independently here (n ≤ 4, exact integer arithmetic):

| `n` | functions | `AS ≥ 2` | `AS ≥ 3` | `AS = n` | mean `AS` |
|---|---|---|---|---|---|
| 2 | 16 | 2 | 0 | 2 | 1.0 |
| 3 | 256 | 48 | 2 | 2 | 1.5 |
| 4 | 65,536 | 43,030 | 522 | 2 | 2.0 |

The `n = 4` row matches the agent's computation exactly, and the mean `AS = n/2` is a
consistency check. The `n = 5` row (agent's run, not repeated here): `AS ≥ 2` holds for
4,170,984,724 of 4,294,967,296 = 0.9711; `AS = 5` holds for exactly 2 functions
(parity and its negation).

**Largeness holds, hugely.** Density 0.9711 against a permissive bound `2^{-n} = 0.03125`
— it clears the bar by a factor of 31. And it is constructive: `O(n·2^n)` bit
operations.

**Usefulness fails, concretely.** The 64 affine functions `f(x) = a·x ⊕ b` have
`AS = |a|`. So 52 of 64 (81.25%) satisfy the property, including parity itself. A
property that accepts 81% of the *lowest-complexity* functions cannot certify hardness
against linear circuits, let alone `P/poly`. That is the tension in one line: the
statistic is large precisely because it is cheap, and cheap statistics cannot see
hardness.

**A degenerate check.** At `n = 5`, every function is an OR of at most 32 minterms, so
every one of the `2^32` functions sits in a depth-2 circuit of at most 68 gates. Any
property useful against "depth-2, 68 gates" is empty, failing largeness outright. At
this scale the tension is realised degenerately — when *everything* is easy, a useful
property has no elements.

**What this is not.** No pseudorandom generator exists at `n = 5`; the Razborov–Rudich
argument was not run; no circuit lower bound is proved and nothing here bears on
P vs NP. It is an exact finite illustration of why "large" and "useful" pull against
each other. The agent correctly rejected the AC⁰/parity option for the same reason: at
`n ≤ 5` parity is trivially in AC⁰ by a small DNF, so brute force cannot exhibit the
separation.

---

## The claim landscape, 2024–2026

Thirteen distinct P vs NP claims screened. All self-published; none refereed. Venues:
5 Zenodo, 4 viXra, 2 arXiv, 1 GitHub, 1 Cambridge Engage. Directions: 4 claim `P = NP`,
8 claim `P ≠ NP`, 1 unstated. Types: 3 Lean formalisations, 1 algorithm with complexity
analysis, 9 proof sketches.

**The failure mode is uniform: 12 of 13 assert the decisive step rather than prove it.**
For `P = NP` claims the missing step is the all-inputs polynomial bound; for `P ≠ NP`
claims it is the transfer or lower-bound lemma. Subtypes overlap — restricted family or
custom machine model (7), hard lemma imported as an axiom (4), no complexity bound at
all (4).

**The barriers are essentially unaddressed.** Three claims mention them; none exhibits a
non-relativising ingredient or analyses an oracle. The one `P ≠ NP` claim whose
impossibility argument is model-uniform has Baker–Gill–Solovay applying on its face.

**Lean does not rescue a claim.** All three Lean formalisations exist, and none
establishes the classical statement:

- One is conditional: the Lean checks the chain, but Tardos, Maurras, GLS, Cook, Karp
  and Rao are imported as axioms, and the key `M3P ∈ P` is not independently verified.
- One is `zizorobotics/pvsnp-lean`, which defines no `P` or `NP` and proves its own
  solver runs in `2^n` (note 17).
- One proves a real theorem in a custom machine model, which its own README concedes is
  "weaker than classical P≠NP".

That last point is the general lesson: **Lean raises the cost of hiding an arithmetic
error, not the cost of hiding a definition gap or a weaker theorem.** A machine-checked
proof of the wrong statement is still machine-checked.

**No claim was a near miss.** Nine are non-arguments (difficulty-as-evidence, semantic
ambiguity, undefined functions). None failed on a subtle technicality — every one fails
where a referee looks first.

---

*(Further sections appended as the remaining agents report.)*
