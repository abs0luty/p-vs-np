# 19 — The open Hadamard orders: what arithmetic already settles

Round three of the swarm, aimed at Hadamard matrices. The target is not P vs NP but a
concrete finite question where a correct answer is possible: 79 orders below 10,000 have
no known Hadamard matrix.

## The frontier

The archive at `math74.com/Hadamard` covers 2421 of the 2502 admissible orders below
10,000 (admissible = `1`, `2`, or a multiple of 4). The 81 it marks "no construction
known" include two above my scrape range; the 79 I extracted are:

    2396, 2676, 2876, 2956, 3004, 3452, 3628, 3788, 3884, 4076, 4124, 4156, 4348,
    4412, 4460, 4676, 4748, 4892, 5028, 5036, 5132, 5276, 5308, 5468, 5692, 5708,
    5748, 5752, 5756, 5804, 5884, 5892, 5948, 5996, 6172, 6236, 6268, 6284, 6316,
    6332, 6476, 6652, 6668, 6852, 6876, 6988, 7132, 7148, 7180, 7324, 7388, 7484,
    7628, 7716, 7876, 7916, 7924, 7948, 8108, 8156, 8252, 8348, 8380, 8396, 8684,
    8812, 8828, 8860, 9004, 9148, 9308, 9356, 9388, 9484, 9532, 9596, 9692, 9716, 9836

None is Paley-reachable (`n−1` and `n/2−1` are never prime powers for these), and 61 of
the 79 have `n/4` prime.

## The structural theorem: multiplication can never reach them

**Claim.** No `n ≡ 4 (mod 8)` with `n > 4` is a Kronecker product of smaller Hadamard
matrices.

**Proof.** A Hadamard matrix of order `>1` has `n` even and `n ≡ 0 mod 4` unless `n = 2`,
so `v₂(n) ≥ 1` for every order `n > 1`, with `v₂ = 1` only at `n = 2`. A product of `k ≥ 2`
factors therefore has `v₂ ≥ k`. If `n ≡ 4 (mod 8)` then `v₂(n) = 2`, so a two-factor
product needs `v₂(a) = v₂(b) = 1`, forcing `a = b = 2` and `n = 4`. Three or more factors
need `v₂ ≥ 3`. Nothing else is possible. ∎

**This is unconditional.** It does not depend on which constructions are known or which
are discovered later; it says the Kronecker route can never produce an order ≡ 4 mod 8
above 4. Since 78 of the 79 open orders are of that form, they are permanently
unreachable by order multiplication.

**Correction to my own framing.** My brief said multiplication requires `a, b ≥ 4`. That
is imprecise: a factor of 2 is allowed, but it forces `n = 4`. The conclusion is
unchanged, the reasoning was not.

## Computed: the multiplicative closure adds nothing

Verified here, independently of the agent:

| quantity | value |
|---|---|
| admissible orders ≤ 10,000 | 2,502 |
| known orders (= admissible − open) | 2,423 |
| multiplicative closure of the known set | **2,423** |
| orders added by multiplication | **0** |
| open orders inside the closure | **none** |

So multiplication from the current known set closes nothing at all below 10,000 — not
merely "little". The closure equals the known set exactly.

## The single exception, and why it changes nothing

**5752 = 8·719** is the one open order with `v₂ = 3` rather than 2, and the only open
order admitting any nontrivial factorisation into admissible orders at all:
`5752 = 2 · 2876`. Since `2876` is itself open, this gives nothing — and `2876` has
`v₂ = 2`, so it inherits the same impossibility. One doubling would close 5752 *if*
`H(2876)` were constructed first, but there is no route to 2876 either.

## The halving test

If `N = 2·K` with `H(K)` known, then `H(N) = H(K) ⊗ H(2)` closes `N`. For the 78 orders
with `v₂ = 2`, `N/2 ≡ 2 (mod 4)` and `N/2 > 2`, so `N/2` is not an admissible order and no
`H(N/2)` can exist at all. For 5752, `N/2 = 2876` is open. **No open order is reachable by
doubling either.**

## What this does and does not say

It is a definitive negative about *constructions*: the 79 orders cannot be closed by
Kronecker products, doubling, or any composition of those, now or ever. That narrows the
search to genuinely new constructions — sequence-based routes (Williamson, base
sequences, T-sequences, Goethals–Seidel) and direct search.

It says **nothing about existence**. All 79 are expected to exist under the Hadamard
conjecture; they simply admit no Kronecker construction from smaller matrices. "Not
reachable by multiplication" is not "no matrix exists", and the two must not be conflated.

This also explains why the archive is stuck where it is: the remaining orders are exactly
the ones that arithmetic cannot help with, so each needs its own construction. The
August 2026 breakthrough attacked twelve such orders directly, one at a time, and that is
the only method that can work here.

## The literature disagrees with itself about how many orders are open

Three different numbers are in circulation for "how many orders below 10,000 remain open",
and they are all defensible:

| source | count | status |
|---|---|---|
| `math74.com/Hadamard` archive | **79** | current as of Nov 2026 |
| Egan–Kotsireas–London–Ó Catháin survey, **abstract** | **85** | v2, 3 Nov 2026 |
| same survey, **PDF body and Table 5** | **95** | stale |

I confirmed the abstract figure directly: it reads "the 85 orders up to 10,000 at which no
Hadamard matrix is currently known", and the v2 comments say "Updated to reflect 10
additional orders closed since our initial upload." But `95 − 10 = 85` while the PDF body
(and Table 5, which sums to 95) was never updated. So the survey has an internal
propagation bug: the metadata and abstract moved, the manuscript did not.

**The survey also lags the archive on specific orders.** Sixteen orders that the survey
lists as open have explicit construction expressions in the archive:

    2572, 3356, 3436, 3820, 4204, 4792, 5164, 5912, 6712, 6796, 7516, 7572,
    8248, 8332, 8696, 9260

None of these is among the 79. So the discrepancy does not close any target directly — but
it is a reminder that "the literature says X is open" is weaker evidence than it looks.
The agent could not independently verify those sixteen matrices, and the survey itself
(Remark 8) documents erroneous construction claims in the literature at orders 2076 and
6108, so they should be treated as archive-asserted rather than confirmed.

**A semantic point worth keeping.** The archive's label is `no construction known`, which
is a statement about its program, not about mathematics. The survey's "no Hadamard matrix
is currently known" is epistemic. **No source proves any of these orders impossible**, and
none could — every one is a multiple of 4, exactly where existence is conjectured. Reading
"Unknown" in the archive as "does not exist" would be a category error.

## Status of the three smallest targets

| order | factorisation | archive | survey | any partial result? |
|---|---|---|---|---|
| 2396 | 4·599 | no construction | open, "smallest open order" | none |
| 2676 | 4·669 = 12·223 | no construction | open | none |
| 2876 | 4·719 | no construction | open | none |

No source dated after August 2026 claims a construction at any of the 79. The twelve
orders resolved in August 2026 were all below 2000, and the follow-up work extended
above 2000 but not into this set.
