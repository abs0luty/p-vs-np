# 24 — Round six: average-case 3-SAT, and the boundaries of "subexponential"

This round asked a narrower question than the claim audits: outside 3-SAT, discrete log and RSA,
where does a subexponential algorithm actually exist, and where does the word get used loosely.
The first strand is average-case 3-SAT; the rest are recorded below as they report.

## Local search at clause density 3.7, measured to `n = 10^6`

**The empirical result.** A plain WalkSAT/SKC local search (noise `0.5`, cap `30n` flips) solved
**50/50** random 3-CNF instances at `n = 10^6`, `c = 3.7` (`m = 3.7·10^6`), with median 6.04M
flips (8.6 s). At `n = 10^5` it solved 30/30; at `n = 10^4`, 100/100. At `c = 3.8` it solved 10/10
at `n = 10^6` (median 9.5M flips).

**I re-ran the measurement independently** (fresh seeds, `30n` flip cap, 30 instances each):

| `n` | successes | median flips | flips / `n` |
|---|---|---|---|
| `10^3` | 30/30 | 5,216 | 5.22 |
| `10^4` | 30/30 | 60,126 | 6.01 |
| `10^5` | 30/30 | 599,435 | 5.99 |

The agent measured 4.8–6.1 across `10^3`–`10^6`; my runs reproduce that range. So the observed
flip count is **linear in `n`** over four orders of magnitude, at constant 5–6 per variable.

**What this is and is not.** It is a sample rate, not an asymptotic theorem. It is also not
surprising: `c = 3.7` is below the clustering transition `α_d ≈ 3.86`, and local search is expected
to work there. The interesting part is the *cost*, not the success.

**No provable algorithm reaches it.** The proven polynomial-time search bounds stop at `c < 3.52`
(Kaporis–Kirousis–Lalas; Sorkin), with 3.42 from their first greedy analysis and 3.26 for optimal
myopic algorithms (Achlioptas–Sorkin). Rigorous guarantees for WalkSAT itself are only of order
`ρ·2^k/k` (Coja-Oghlan–Frieze), far below 3.7. So the gap between experiment and proof at `c = 3.7`
is exactly a constant-width interval. If one could prove constant success probability with `O(n)`
flips, repetition would give a polynomial-time algorithm for this ensemble — that proof is absent,
and it is average-case only, with no implication for P vs NP.

**The real threshold is a budget artefact.** With a `100n` flip cap at `n = 10^5`, WalkSAT's 50%
crossing is `c ≈ 3.93`: 30/30 at 3.9, 19/20 at 3.92, 0/20 at 3.95, 0/10 at 4.0. But every failure
hit the cap, and raising the cap from `100n` to `1000n` at `n = 10^4` moved 4.0 from 1/20 to 7/20.
**These are not UNSAT proofs.** What is being measured is the runtime distribution, not the
satisfiability threshold.

**Other algorithms on the same instances** (50% crossings, `n = 10^4`):

| algorithm | 50% `c` | at `c = 3.7` |
|---|---|---|
| random-literal unit clause | 2.12 | 0/100 |
| shortest-clause unit propagation | 2.74 | 0/100 |
| global degree-greedy | 3.29 | 0/100 |
| DPLL + unit propagation/MOMS | — | see below |

DPLL medians: 39 nodes at `n = 128`, 152 at 256, 1,900 at 512 (p90 53,504), and 3/6 solved at
`n = 1000` under a 300k-node cap. The earlier "polynomial fit" at `n = 128` was a finite-size
artefact; the growth is visibly super-polynomial by `n = 512`.

Survey propagation / SID works above the clustering threshold — 10/10 at `c = 4.0–4.1`, 8/10 at
4.15, 3/10 at 4.2 — but at `c = 3.7` its messages become trivial after one round, so its success
there is WalkSAT cleanup, not evidence for SP.

**Published reading.** The 30 Nov 2026 Achlioptas–Vorobyev preprint proves the satisfiability
threshold is `≤ 4.26678429403`; it gives no solver. The 2025 PNAS local-equations work predicts
Focused Metropolis Search beyond `α_d ≈ 3.86` and CDA-guided decimation near 4.08. The `c = 3.7`
result is consistent with being below `α_d` and contradicts none of the proven lower bounds.

**Bottom line.** At `c = 3.7` a simple stochastic local search succeeds on every tested instance up
to `10^6` variables with observed linear cost. No *provably* polynomial-time w.h.p. algorithm is
known to reach that density; the best proven is 3.52. The gap is average-case evidence versus a
proof, and it is the honest boundary of this strand.

Code: `sat_scaling/satlab.cpp` (gitignored working directory).
