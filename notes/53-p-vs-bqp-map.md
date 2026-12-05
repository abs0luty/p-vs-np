# 53 — P vs BQP: the map, and what is formalisable

A surveyed map, written to decide what a Mathlib-free Lean development can honestly contribute. Claims
marked **[verified]** were spot-checked at source during this round; others are cited and should be
treated as reported until checked.

## Containments

`P ⊆ BPP ⊆ BQP ⊆ AWPP ⊆ PP ⊆ PSPACE`, and `BQP ⊆ QMA ⊆ PP`; `PP^BQP = PP` (BQP is low for PP)
[BV97, ADH97, FR99]. Every strictness is open.

* BQP vs NP: no unconditional containment either way. Oracles give `NP^A ⊄ BQP^A` (BBBV) and
  `BQP^A ⊄ MA^A` (Watrous).
* BQP vs PH: no unconditional relation; Raz–Tal give `BQP^O ⊄ PH^O` [RT22].
* BQP vs QMA: `BQP ⊆ QMA`; separation open. Cakan **[verified]** gives a classical oracle with
  `P^O = BQP^O = QCMA^O = QCMAH^O ⊊ QMA^O`. Bostanci–Huang–Vaikuntanathan **[verified]** separate
  `QMA` from `QCMA` and `BQP/qpoly` from `BQP/poly` relative to classical oracles.

## Oracles and the barrier

Bernstein–Vazirani [`f_s(x) = s·x`]: one quantum query recovers `s` with certainty, deterministic
classical query complexity is exactly `n`, randomized success is `≤ 2^{k−n}` after `k` queries — the
first oracle with `BQP^A ⊄ BPP^A`. Simon gives an exponential separation (`O(n)` quantum vs
`Ω(2^{n/2})` classical). Aaronson gives `BQP^A ⊄ PH^A` [arXiv:0910.4698]. Conversely, Fortnow–Rogers
**[verified]** construct a relativized world with `P = BQP` **and infinite PH**. So relativization alone
neither proves nor refutes `P = BQP`; what it forbids is any *black-box* proof, and the specific BV/Simon
oracles force any proof of `P = BQP` to be non-relativizing. Algebrization [AW08] extends the barrier to
arithmetization.

## If P = BQP

Then `BPP = P`, and factoring, discrete log, order finding, Pell, and all abelian hidden-subgroup
problems are in P; RSA and ECC fall. Every BQP-complete promise problem (Jones-polynomial
approximation, circuit output probabilities, guided-Hamiltonian energies) collapses to P. It does not
imply PH collapses (Fortnow–Rogers), nor `P = NP`, `P = PSPACE`, or `BQP = QMA`. Sampling advantages
(random-circuit sampling, BosonSampling, IQP) and query-model advantages survive, because `P = BQP`
concerns explicit circuits and does not relativize. With `P ≠ NP`, `BQP ≠ NP`.

## Recent items (cited, not all spot-checked)

Bouland–Huang–Natarajan–Shalit–Tal (2026, arXiv:2609.25680): oracle with `BQP^O ⊄ IP^O` via
Forrelation. Schrödinger-operator dynamics is BQP-hard (arXiv:2411.05120). 2-local guided-Hamiltonian
energy estimation is BQP-complete (Weg25). Hardware results (Willow RCS 2024, Quantum Echoes 2025) are
complexity-based estimates, not lower bounds.

## Ranked formalisable targets (exact, non-asymptotic, over ℚ(√2))

1. **Bernstein–Vazirani, instance n = 2.** Upper: `(H^{⊗2}⊗I) U_{f_s} (H^{⊗2}⊗H)|00,1⟩ = |s⟩|−⟩` with
   one query; lower: any `≤ 1`-query deterministic algorithm errs on some secret. The exact core of
   `BQP^A ⊄ BPP^A`.
2. **Deutsch.** Four-dimensional: `(H⊗I) U_f (H⊗H)|0,1⟩ = ±|f0⊕f1,1⟩`; one query; the classical lower
   bound is two queries. The smallest complete verified advantage.
3. **Deutsch–Jozsa, n = 2.** `H^{⊗2} U_f H^{⊗2}` yields `00` iff constant with certainty; `≤ 2`
   classical queries cannot decide; three suffice.

Grover: the celebrated `Θ(√N)` is bounded-error and asymptotic, and the exact quantum query complexity
of total OR is `Θ(N)` — so the asymptotic statement is not a target. But the *marked-item promise* at
`N = 4` has an exact one-query algorithm; see [note 57](57-quantum-query-targets.md), which corrects the
blanket dismissal.

## Do not attempt here

`P = BQP` or `P ≠ BQP`; unconditional `BQP ⊄ PH`; BQP vs NP; Shor; Raz–Tal/Forrelation lower bounds;
general Grover optimality; QMA-completeness of Local Hamiltonian; RCS supremacy hardness; or defining
BQP as a machine class with error reduction — stay with finite circuits and the query model.

## Sources

* BV97, Sim97, Sho97, ADH97, BBBV97: *SIAM J. Comput.* 26(5), 1997.
* Fortnow–Rogers, *JCSS* 59(2):240–252, 1999; <https://arxiv.org/abs/cs/9811023>.
* Aaronson–Wigderson, algebrization: <https://scottaaronson.com/papers/algstoc.pdf>.
* Raz–Tal, *J. ACM* 69(4):30, 2022; <https://arxiv.org/abs/1803.04402>.
* Bostanci–Huang–Vaikuntanathan, ECCC TR26-020: <https://eccc.weizmann.ac.il/report/2026/020/>.
* Cakan: <https://arxiv.org/abs/2611.26574>.
* Aaronson, BQP vs PH: <https://arxiv.org/abs/0910.4698>.
