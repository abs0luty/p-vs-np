# 57 — Exact quantum query targets: what to build next

A scout ranked the finite quantum query separations available for a Mathlib-free ℚ(√2) formalisation.
Exact constants are marked where verified at source; derivations are marked as such.

## Ranked

**1. Deutsch–Jozsa, n = 2.** `Q_E = 1` with certainty; classical deterministic `D = 2^{n−1}+1`, i.e. 3 at
`n = 2` [de Wolf §2.4.1; Abbott]. Zero-error randomized does not help (`R_0 = D`). Under bounded error the exact n=2 optima are
**2 queries: 1/4** (distinct points, tie-break 1/4; the textbook 1/3 is suboptimal) and **1 query:
worst-case 1/2, uniform-prior 1/4** — see [note 68](68-dj-bounded.md), which corrects this note's
earlier 1/3 and 1/2-on-the-prior figures. Field ℚ(√2) (final amplitudes rational).

**2. Grover with the marked-item promise, N = 4.** The blanket dismissal in [note 53](53-p-vs-bqp-map.md)
("Grover is not a target") is right only for the asymptotic/bounded-error statement. With the promise
"0 or exactly one marked", `H^{⊗2}|00⟩`, a phase oracle `O_t`, and the diffusion
`D = 2|ψ⟩⟨ψ| − I` give `D O_t |ψ⟩ = |t⟩`: **one exact query** (derivation, standard). Deterministic
needs 4; randomized 2 reach error 1/4; 1 query has error ≥ 1/2. This is the smallest exact Grover and
is pure rational arithmetic. Do not attempt N = 8 — the exact value is not verified.

**3. Hidden shift on `Z₂²` with the bent function `x₁x₂`.** Exact one-query algorithm iff `f` is bent
[Childs–Kothari–Ozols–Rötteler; Rötteler]. The preparation is the **uniform** state `|+⟩^{⊗2}`, then
one shift query, one Hadamard, the sign correction by `f̂(y) = ±1/2`, and a final Hadamard; all
amplitudes rational. (An earlier version of this note wrongly said to prepare `Σ_x f(x)|x⟩`; that
circuit provably does not output `|s⟩` — see [note 62](62-hidden-shift.md).) Classical deterministic and
randomized (error < 1/2) need 3. Structurally distinct from Deutsch — a Fourier/bent oracle.

## Avoid

* **Simon at n = 2, 3:** asymptotics `Θ(n)` quantum vs `Θ(2^{n/2})` classical are known [Cai–Qiu], but
  no source gives exact optimal constants; a 1-query success probability of 1/2 and 2-query 3/4 are
  derivable, certainty is not.
* **Grover N = 8:** the exact lower bound `≥ 2` from Dohotaru–Høyer is verified, but no 2-query exact
  algorithm is known (two iterations give 0.945).
* Element distinctness, Forrelation (amplitudes often outside ℚ(√2)), graph properties: no exact small
  instances found.

## Verification status

DJ constants and Simon asymptotics are from de Wolf's lecture notes and cited papers; the Grover_4 and
hidden-shift derivations are the scout's and have not been independently re-derived here. They should be
checked when formalised — the Lean development is the check.

## Sources

* de Wolf, *Quantum Computing: Lecture Notes*: <https://arxiv.org/abs/1907.09415>.
* Abbott, *The Deutsch–Jozsa Problem*: <https://arxiv.org/abs/0910.1990>.
* Beals–Buhrman–Cleve–Mosca–de Wolf: <https://arxiv.org/abs/quant-ph/9802049>.
* Dohotaru–Høyer: <https://arxiv.org/abs/0810.3647>.
* Cai–Qiu: <https://arxiv.org/abs/1610.01920>.
* Childs–Kothari–Ozols–Rötteler: <https://arxiv.org/abs/1304.4642>.
* Rötteler: <https://arxiv.org/abs/0811.3208>.
