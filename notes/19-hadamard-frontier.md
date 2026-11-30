# 19 — The open Hadamard orders: what arithmetic already settles

Round three of the swarm, aimed at Hadamard matrices. The target is not P vs NP but a
concrete finite question where a correct answer is possible: 79 orders below 10,000 have
no known Hadamard matrix.

## The frontier

The archive at `math74.com/Hadamard` covers **2423 of the 2502** admissible orders below
10,000 (admissible = `1`, `2`, or a multiple of 4) and marks exactly **79** as having no
construction. An earlier draft of this note repeated a figure of 2421 / 81 and explained
the pair of extra orders as lying "above my scrape range"; that was wrong. The 79 are the
complete set, all within 1–10,000, and the current archive header agrees with its own data
table. The 79 are:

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

## What has happened since August, and what has not

**Progress elsewhere is real but does not touch our targets.** The main follow-up is
Egan–Kotsireas–London–Ó Catháin, arXiv:2610.27175 (v2, 3 Nov 2026), which independently
verified all twelve August matrices — each a Goethals–Seidel array over an abelian
group — and constructed matrices at sixteen further previously-open orders (2076, 3460,
4844, 6228, 7612, 8996 in a family `4·173·t`, plus 3732, 4492, 5932, 5020, 5788, 8476,
5436, 6644, 7852, 7172), with v2 reporting 26 total closed. **None is 2396, 2676, 2876 or
2956.** Separately, Kline has posted a construction at order 15,896 (Zenodo
10.5281/zenodo.24615122, 28 Nov 2026), which lies above the 10,000 range entirely.

**The one 2396-specific effort found is honest and unsuccessful.** `github.com/DZHI0019/
hadamard-2396-research` (checkpoint 29 Nov 2026) is AI-assisted, explicitly labelled
"SOMA", and says verbatim: *"Status: unsolved. … It does not claim to construct a real
Hadamard matrix of order 2396, nor to prove its nonexistence."* Its verified content is
nine explicit binary pairs of length 1197 on `F₃² × C₁₉ × C₇`; the strongest satisfies 222
of 1196 non-identity correlations, and the expanded 2396-square sign matrix has
1,165,878 non-orthogonal row pairs out of 2,869,210 — **not Hadamard**. It also excludes
one narrow multiplier-symmetric family by exact enumeration.

Two things are worth taking from that repository. First, someone else is attacking this
order with the same general machinery and has not succeeded — useful calibration against
overconfidence. Second, the work is scoped honestly, which is the standard to hold our own
agents to.

**The Legendre route is live but has not been tried at our length.** The 2026
constructions use Legendre quadruples of lengths **522, 572 and 646** — never 598. Order
668 came from length 166, so the pattern for `4·599` is a Legendre quadruple of length
598, sitting between 572 and 646. Nothing is known to be impossible there; it is simply
unattempted in public. That is the most promising single target in this round, and it is
what several of the running agents are aimed at.

**Also checked and negative:** no extension by Alpöge, Voinov or Reynolds-Haertle beyond
the twelve; OEIS A007299 records those twelve but says nothing about 2396; `hadamards.com`
covers only `n ≤ 300`, so 599 is untracked there.

## Necessary conditions: no obstruction, but the search space was mis-sized

For four symmetric ±1 circulants `A₁…A₄` of order 599 with `ΣAᵢ² = 2396·I`, let `r_i` be
the row sums and `k_i` the number of `+1` entries, so `r_i = 2k_i − 599`.

**Row-sum condition.** Applying the identity to the all-ones vector and using
`A_i²j = r_i²j` gives `Σ r_i² = 2396`. Each `r_i` is odd and `|r_i| ≤ 47`.

**Correction: there are 28 admissible profiles, not 26.** An earlier agent reported 26 and
searched only those, which means its search space was short by two. I enumerated odd
quadruples independently:

| quantity | value |
|---|---|
| admissible `\|r\|` multisets with `Σ r_i² = 2396` | **28** |
| distinct `λ = n + ½Σ r_i` values | 12, namely 555, 563, …, 643 |
| all `λ ≡ 3 (mod 4)` | yes |
| profiles containing `\|r\| = 47` | 2 |

Since `A_i ↦ −A_i` preserves the condition, WLOG `a_i(0) = +1`, forcing `r_i ≡ 3 (mod 4)`
and therefore fixing each sign: `r_i = +|r_i|` when `|r_i| ≡ 3`, else `−|r_i|`. So `λ` is
determined by the profile. Sample: `(|r|) = (1,3,19,45)` gives `λ = 587`, matching the
agent's table.

**Fourier condition.** The DFT diagonalises each circulant, so the matrix identity is
equivalent to `Σ_i λ_i(ω)² = 2396` for every 599th root of unity `ω`. Symmetry makes each
`λ_i(ω)` real. Writing `β_i = Σ_{s∈S_i} ζ^s`, the non-augmentation part is
`Σ β_i² = 599`, which is satisfiable over `Z` since `599 = 22² + 9² + 5² + 3²`. At the
unique prime above 599 the congruence `β_i ≡ k_i (mod P)` is compatible because
`Σk_i² = 599(λ+1) ≡ 0 (mod 599)`. **No contradiction arises.**

**Off-diagonal congruences.** With `c_i(t) = (A_i²)_{0,t}` one has
`c_i(t) = 599 − 4(k_i − N_i(t))`, so `c_i(t) ≡ 3 (mod 4)` for `t ≠ 0` and the identity is
equivalent to the supplementary-difference-set condition `Σ_i N_i(t) = λ` for all
`t ≠ 0`. Modulo 8 the count of `3`s must be odd, which is exactly what `Σc_i ≡ 0 (mod 8)`
requires. **No further parity condition.**

**Prime order adds nothing.** Over `Q`, `Q[C₅₉₉] ≅ Q × Q(ζ₅₉₉)` and the augmentation
ideal is a field — but over `Z` the correct object is the fibre product
`Z[C₅₉₉] ≅ {(m,f) ∈ Z × Z[ζ] : m ≡ f (mod 1−ζ)}`, an order of index 599, whose
augmentation ideal `(1−ζ)Z[ζ]` is *not* a field. The ramified congruences reduce to
`599 | Σk_i²`, automatic. So the field/order structure forces nothing new.

**Conclusion: 599 is not ruled out by any modular, parity, Fourier or ramification
obstruction.** The conditions are equivalent to `Σr_i² = 2396`, the SDS `λ`-condition, and
`λ ≡ 3 (mod 4)`, and all are simultaneously satisfiable. That cuts both ways: there is no
shortcut proof of impossibility, and equally no shortcut construction — a search at 599
has to be a genuine combinatorial search over the 28 profiles, not a deduction.

**Consequence for the running searches.** Any search that fixed its weight classes from
the earlier 26-profile list was exploring a space that omits two valid profiles, including
both extreme `|r| = 47` cases. That is a plausible reason for an unexplained failure and
should be corrected before the result is interpreted.

## Legendre pairs and quadruples: the arithmetic fixes exactly two targets

This settles what object order 2396 actually needs, which several agents were guessing at.

**Legendre pairs.** For odd `ℓ`, sequences `a, b ∈ {±1}^ℓ` form a Legendre pair when
`P_a(s) + P_b(s) = −2` for all `s ≠ 0`, where `P` is periodic autocorrelation. Summing
over `s` gives `(Σa)² + (Σb)² = 2`, forcing `ℓ` odd. A bordered two-circulant array gives

    Legendre pair of length ℓ  ⟶  Hadamard matrix of order 2ℓ + 2.

**Legendre quadruples.** Four `±1` sequences of **even** length `m` whose periodic
autocorrelations sum to `−4` at every `s ≠ 0`; a bordered Goethals–Seidel array gives

    Legendre quadruple of length m  ⟶  Hadamard matrix of order 4m + 4.

The August 2026 `H(668)` is exactly this with `m = 166 = 167 − 1`.

**For order 2396 both routes land on specific lengths:**

| route | required length | admissible? | composite? |
|---|---|---|---|
| pair, `2ℓ+2 = 2396` | `ℓ = 1197` | yes (odd) | `1197 = 3²·7·19` |
| quadruple, `4m+4 = 2396` | `m = 598` | yes (even) | `598 = 2·13·23` |

**One of those lengths is provably unavailable for the pair route in the naive sense and
one is not.** A pair at `ℓ = 598` is impossible — `ℓ` must be odd — but `598` is the
*quadruple* length, not the pair length, so that is not an obstruction. Both `1197` and
`598` are legitimate targets.

**Verified here.** The Legendre symbol gives an explicit pair at `ℓ = 599`: with
`A = [1, L]` and `B = [1, −L]` where `L(j) = (j|599)`, I checked all 598 non-zero shifts
and `P_A(s) + P_B(s) = −2` holds for every one, with `ΣA = ΣB = 1` as the theory requires.
That yields `H(1200)`. So the construction machinery works and is verified at the prime
adjacent to 599.

**Why the classical families miss our target.** The known infinite families of Legendre
pairs cover odd primes, lengths with `2ℓ+1` a prime power, `2^k − 1`, and `p(p+2)`. For
our targets: `2·1197 + 1 = 2395 = 5·479` is not a prime power, `1197` is not of those
forms, and `598` is even. So neither target is produced by the classical construction —
which is precisely why the August 2026 team had to search rather than deduce.

**And the survey's published quadruple lengths are** 166, 178, 418, 442, 522, 572, 646 —
never 598. The one public attempt at 2396 I found (`DZHI0019`) worked the pair route at
length 1197, and got as far as 222 satisfied correlations out of 1196.

**The honest bottom line.** Order 2396 needs either a Legendre pair of length 1197 or a
Legendre quadruple of length 598, neither of which is known, and neither of which is
proved impossible. Both are composite lengths outside the classical families. A search
that finds either settles the smallest open Hadamard order.

## What the small prime orders say about 599

An exhaustive enumeration of Williamson quadruples at prime orders `v ≤ 31`, followed by
classification under row negation and permutation, and separately under index decimation:

| `v` | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ordered | 96 | 64 | 192 | 960 | 1,920 | 5,184 | 6,144 | 14,400 | 4,224 | 5,376 | 8,640 |
| classes | 1 | 1 | 1 | 4 | 5 | 15 | 16 | 42 | 11 | 14 | 30 |
| decimation | 1 | 1 | 1 | 2 | 1 | 4 | 4 | 6 | 1 | 1 | 2 |

I checked the `v = 7` row myself by brute-forcing all 16⁴ quadruples of symmetric ±1
sequences of length 7: **960 ordered admissible quadruples**, matching exactly.

**Two structural findings, one of which directly constrains 599.**

First, the row-sum condition is necessary but strongly not sufficient. At `v = 31` the
profiles `(10,15,15,15)` and `(11,13,14,14)` satisfy `Σr_i² = 4v` yet have no solutions at
all; likewise `(11,11,13,13)` at `v = 29`. So passing the profile filter is a weak filter.

Second — and this is the useful one — **the `C = D` degenerate family is Turyn's, not a
general phenomenon.** Turyn's construction gives symmetric circulant Williamson matrices
with `C = D` and `A, B` differing in exactly one entry whenever `q = 2v − 1` is a prime
power `≡ 1 (mod 4)`. Restricted to prime `v ≤ 31`, that happens exactly at

    v ∈ {3, 5, 7, 13, 19, 31},

and precisely those orders carry degenerate solutions. The remaining primes
`11, 17, 23, 29` have only *generic* classes with four distinct rows. I verified the
arithmetic: `2·599 − 1 = 1197 = 3²·7·19` is **not** a prime power.

**Consequence for 599: the Turyn/Paley degenerate family cannot occur.** Any solution at
599 must be generic — four distinct rows, no one-entry `A,B` reduction, no Paley
inheritance. That is a real structural constraint on what a search should look for, and it
rules out the most attractive shortcut.

**What it does not tell us.** Every prime `≤ 31` has solutions, and generic classes appear
at every non-Paley prime tested, so the data neither predict nor exclude 599. The agent
labelled any inference beyond this as speculation, which is the right call. The honest
statement is: the solution at 599, if it exists, has no Paley structure to exploit, so it
must be found by search over the generic classes.

## Goethals–Seidel is a wider class than Williamson

The archive's `G(...)` is the **general Goethals–Seidel** construction, not Williamson.
Its own legend gives `G(set)` as "order 4 × length" and `B(n,k)` as order `4(n+k)`, so
`G(B(166,1)) = 4(166+1) = 668`. Williamson is the special case where the four circulants
are symmetric.

**Validated at both ends.** Small orders: for `m = 1..8` the agent found four circulant
`±1` matrices satisfying `AAᵀ+BBᵀ+CCᵀ+DDᵀ = 4mI`, built the array and confirmed
`HHᵀ = 4mI` for orders 4–32. Large: it downloaded the archive's order-1388 specification
`G(B(342,5))` — a bordered group-developed array over `Z₂×Z₃×Z₅₇` — reconstructed the full
1388×1388 matrix and verified `HHᵀ = 1388·I` exactly, every off-diagonal entry zero.

**What 2396 needs in this variant:** four circulant `±1` matrices of order 599 with
`AAᵀ+BBᵀ+CCᵀ+DDᵀ = 2396·I`, i.e. four `±1` sequences over `Z₅₉₉` whose periodic
autocorrelations sum to zero at every non-zero shift.

**One structured subfamily is excluded.** If all four sequences have *constant* off-peak
autocorrelation (arising from cyclic difference sets), the only possible constants at
`v = 599` are `{−1, 55, 287, 595}`, and no four of these sum to zero. So the
difference-set subfamily cannot work at 599 — another shortcut closed.

**The searching attempt failed and said so.** A multiplier-invariant annealing search over
orders 13, 23, 26, 46 found no zero-cost solution — but, critically, it also failed to
recover the archive's known order-892 case at `p = 223`. So the heuristic is weak and its
failure at 599 is **not** evidence of nonexistence. That self-check is exactly what the
earlier uncalibrated attempt lacked.

## Conference and skew-Hadamard routes: closed by congruence

**Correction to my own brief.** I wrote that a conference matrix of order `n` gives a
Hadamard matrix of order `n+1`. **That is wrong.** A conference matrix of order `m > 1`
has `m` even, so `m+1` is odd and greater than 1, and no Hadamard matrix has odd order
above 1. The correct theorem is

    conference(m)  ⟹  Hadamard(2m),

via `H = [[C+I, C−I],[C−I, −C−I]]` for symmetric `C`. I verified it: the Paley conference
matrix of order 6 satisfies `CCᵀ = 5I`, and the array gives `HHᵀ = 12I` exactly.

**Both routes are then closed by parity alone, for all 79:**

- **Conference of order `N−1`:** `N−1` is odd, and every open `N ≡ 0 (mod 4)`, so `N−1 ≡ 3
  (mod 4)`. No conference matrix of odd order `> 1` exists. Closed for all 79.
- **Skew Hadamard of order `N/2`:** for the 78 orders with `N ≡ 4 (mod 8)`, `N/2 ≡ 2
  (mod 4)` and `N/2 > 2`. A skew Hadamard *is* a Hadamard matrix, so its order must be 1,
  2, or `≡ 0 (mod 4)`. Closed for 78 by admissibility.
- **The one exception, 5752:** `N/2 = 2876 = 4·719` is admissible, so this route would work
  if `H_skew(2876)` existed — but 2876 is itself open, and any such object already solves
  2876. So the only content is the implication `H_skew(2876) ⟹ H(5752)`.

**Result: zero of the 79 open orders is reachable by the conference or skew-Hadamard
route.** Combined with the earlier result that multiplication reaches none either, the
elementary constructions are now exhausted — every route that used to close orders is
provably unavailable here, and each remaining order needs its own sequence search.

## The systematic sweep: every known family, zero hits

One agent parsed all ten order-range pages of the archive and re-derived the open list
independently: **2,423 of 2,502 admissible orders carry a construction, exactly 79 do
not, matching the extracted list bit-for-bit**. It then tested every construction family
the archive uses against all 79:

| family | test | hits |
|---|---|---|
| Kronecker / doubling | `n = ab`, `2·(n/2)` | 0 |
| Paley I | `n−1` a prime power `≡3 (mod 4)` | 0 |
| Paley II | `n/2−1` a prime power `≡1 (mod 4)` | 0 |
| Conference `MC` | Paley plus stored 46, 442, 1574, 3646 | 0 |
| Direct `4t` families | T-sequence, A, SK, W-block, B, T-matrix | 0 |
| Array products | `G(T,W)`, `G(T,WT)`, `G(T,P1)`, `G(T,M)`, `G(T,M2)` | 0 |
| Miyamoto I/II | `q` a prime power | 0 |
| Yamada | 2 arithmetic matches, 0 with an available input | 0 |
| Seberry–Yamada | 1 arithmetic match, unavailable | 0 |
| `CHK` | 1 numerical pair, invalid | 0 |
| `CG`, `DG`, `CY`, `KW`, `AG` | — | 0 |

**Near misses worth naming.** 8860 and 9532 satisfy Yamada's arithmetic with
`q = 2213, 2381 ≡ 5 (mod 8)` and `s = (q+3)/2 = 1108, 1192`. But Yamada needs a skew
Hadamard matrix of order `s`, and neither is available: Paley fails since `s−1 = 1107,
1191` are not prime powers (`1107 = 3³·41`, `1191 = 3·397`), and no `SK`/`A` pair of order
`s/4 = 277, 298` exists. For `5752`, the `CHK(4,715)` route fails because odd
complex-Golay lengths are exactly `{1, 3, 5, 11, 13}` (Craigen's lemma: product rules
produce only even new lengths), and 715 is not among them.

**Independent confirmation of the structural theorem.** The agent rederived the same
result from the other direction: 78 of the 79 have `v₂ = 2`, and a product of two
Hadamard orders with `v₂(a) + v₂(b) = 2` forces one factor to be 1 or both to be 2, giving
`n = 4`. So those 78 are **multiplicatively inert regardless of future discoveries**.

**Verdict: zero of the 79 is reachable by any known-object route**, and the agent
produced no matrices because there were none to produce. This is the cleanest outcome the
round could have had short of a construction: the entire classical toolkit is now ruled
out by explicit test, not by guesswork, so any future effort must be a direct sequence
search at a specific length.

## The Legendre-quadruple method, reconstructed and validated on 668

One agent recovered the exact 2026 construction rather than guessing at it, and validated
its understanding against the published result.

**The method.** A Legendre quadruple of even length `m` is four `±1` sequences `a,b,c,d`
on `Z/mZ` with

    P(t) := Σ_{s∈{a,b,c,d}} Σ_i s_i·s_{i+t}  =  4m (t=0),  −4 (t≠0).

Equivalently the circulants satisfy `AAᵀ+BBᵀ+CCᵀ+DDᵀ = (4m+4)I_m − 4J_m`. The `4m×4m`
block array with reversal matrices, bordered by a width-4 Hadamard sign block, gives a
matrix of order `n = 4m + 4`.

**Validation.** For order 668, `m = 166 = 167 − 1`. The agent decoded the four 166-bit
words from the Lean formalisation (`google-deepmind/formal-conjectures` PR #4900) and
checked over `Z`: `P(0) = 664`, every other `P(t) = −4`, row sums `(2,0,0,0)`, entries
`±1`, and **`HHᵀ = 668·I` with zero error**. I re-verified the saved matrix myself:
668×668, entries `±1`, `HHᵀ = 668I` exactly. So the method is confirmed, not merely
described.

**The exact object for 2396: a Legendre quadruple of length 598** over `Z/598Z`, with
`P(0) = 2392` and `P(t) = −4` for all `t = 1..597`. On `−1`-sets this is the cyclic
supplementary difference set

    SDS  4-{598; 298, 299, 299, 299; 596}

which I checked: `Σk_i(k_i−1) = 355,812 = (m−1)λ` and `Σk_i − λ = 1195 − 596 = 599`. Note
the parallel exactly mirrors 668: `598 = 599 − 1` with `599` prime `≡ 3 (mod 4)`, just as
`166 = 167 − 1`. Since `m` is even, the row sums come out `(±2,0,0,0)` automatically — no
extra constraint, and no shortcut from it.

**The search failed, and correctly says why.** Simulated annealing on the 2392 spins over
a symmetry-reduced space of about `6×10⁷`, minimising `Σ_{t≠0}(P(t)+4)²`: 12 seeds ×
120 s, ~1.19×10⁹ proposals, best energy **29,152 against a target of 0** (random baseline
~1.44×10⁶). Coverage ≈ `10⁻⁷⁰³` of the symmetry-reduced space.

**The calibration is the decisive part: the same annealer cannot solve `m = 166` at all**
— 12 seeds stall at `E ≈ 2000–2256` after 45 s. So the method is too weak for the problem
it was aimed at, and the failure at 598 is **inconclusive, not evidence of
nonexistence**. That is the opposite of the round's first attempt, which failed at 599
without checking whether it could solve anything known.

**No trivial obstruction.** At `ζ = −1` the necessary condition `ΣX̂(−1)² = 2396` is
satisfiable, with the `y²` sum `599 = 22²+9²+5²+3²` matching parities. So no shortcut
proof of impossibility either.

**Summary of the state of play at 2396.** The object is now specified exactly and
independently of guesswork; the published analogue has been rebuilt and verified; the
classical constructions are all provably unavailable; and no obstruction exists. What
remains is a search over a space of roughly `2^2392` with no Paley structure to exploit —
which is precisely the statement that this is hard, not that it is impossible.

## Calibrated attacks on 3004 and 3452 — and the size ceiling that follows

A separate agent attacked orders 3004 = 4·751 and 3452 = 4·863 with an exact
meet-in-the-middle search, and — unlike the round's first attempt — measured its own reach
before reporting failure.

**Profiles.** For `m = 751` there are **38** admissible `|r|` multisets; for `m = 863`,
**42**. Since `751 ≡ 863 ≡ 3 (mod 4)` and a symmetric odd-length row has its `−1`s in
pairs, `r_i ≡ m (mod 4)` automatically, which fixes each sign uniquely.

**The ceiling, measured.** The MITM solves every odd `m = 3..29` with certificates:

| `m` | 3–17 | 19 | 21 | 23 | 25 | 27 | 29 |
|---|---|---|---|---|---|---|---|
| time | <0.01 s | 0.05 s | 0.3 s | 1.2 s | 8.7 s | 38 s | 155 s |

The table-plus-permutation needs `2^(m+3)` bytes: **17 GB at m=31**, **69 GB at m=33**,
which exceeds the 36 GiB machine. So **the largest size this method solves is v = 29**,
and a failure at `m = 751` — requiring `2^750` entries — says nothing whatever about
existence. That is stated up front rather than buried.

**I re-verified the order-116 certificate myself**, and it holds — with one discrepancy
worth recording. Parsing the four printed rows and building the Williamson array gives
`A²+B²+C²+D² = 116·I` and `HHᵀ = 116·I` exactly. But the **fourth printed row has 30
characters rather than 29** and sums to `−2` rather than the stated `−3`, so the report's
transcription carries a stray character. The 29-length prefix is a valid sequence and the
mathematics is sound; only the transcript is off. Worth noting because it is exactly the
kind of slip that would silently invalidate a hand-copied certificate.

**No alternative route is cheaper.** Base sequences for order `4m` would need
`BS(376,375)` and `BS(432,431)` — 1502 and 1726 free signs, only two fewer than
Williamson's 1504 and 1728. No real gain, and those base sequences are unknown anyway.
Searching T-sequences of length `m` directly costs twice as many signs. A single symmetric
circulant is impossible since circulant Hadamard matrices require order `4u²` and neither
751 nor 863 is a square.

**So Williamson is already the compressed object**, and there is no better encoding to
switch to. That is a useful negative: it closes off the hope that the failure at 599 was an
encoding problem rather than a scale problem.

## T-sequences: both construction routes are blocked, for different reasons

**The object.** `T(t)` is four sequences over `{−1, 0, +1}` with exactly one non-zero entry
per position and zero non-periodic autocorrelation: `N_A(j)+N_B(j)+N_C(j)+N_D(j) = 0` for
`j = 1..t−1`. A Goethals–Seidel array then gives a Hadamard matrix of **order `4t`**. The
four open orders therefore need `t = 599, 669, 719, 739`.

**The energy condition passes for all four**, and I checked each:

| `t` | decomposition | sum |
|---|---|---|
| 599 | `3²+5²+6²+23²` | 599 ✓ |
| 669 | `0²+4²+13²+22²` | 669 ✓ |
| 719 | `3²+3²+5²+26²` | 719 ✓ |
| 739 | `0²+1²+3²+27²` | 739 ✓ |

So no arithmetic obstruction — as with everything else this round, the conditions are
satisfiable and the difficulty is constructive.

**Two routes exist, and they fail on complementary targets**, which I verified:

- **Golay route.** Computed T-sets come from a binary Golay pair with `t = 2g + 1`.
  Exhaustive search for `g ≤ 20` finds binary Golay pairs only at even `g`, so realisable
  `t ≡ 1 (mod 4)`. For `t = 599, 719, 739` the required `g = 299, 359, 369` are all **odd**
  — impossible by this route. For `t = 669`, `g = 334` is even and admissible, but
  `334 = 2·167` is not of the realisable form `2^a 5^b 13^c`, and no `Golay(334)` is known.
- **Classical Turyn route.** `T(4l−1)` needs `l = (t+1)/4`, giving `l = 150, 180, 185` for
  599, 719, 739 — integer, but those Turyn sequences are unknown. For `t = 669`,
  `(669+1)/4 = 167.5` is **not an integer**, so the route does not apply at all.

**So each target is blocked on at least one route and unavailable on the other.** That is a
route-level statement, not a proof that the T-sequences do not exist — the same distinction
that has to be maintained everywhere in this round.

**Validation and calibration.** The agent rebuilt archive orders from the archive's own
T-sets: `G(T(47))` gives an exactly verified 188×188 Hadamard, `G(T(209))` an 836×836 one,
and all 91 published T-sets satisfy the definition. Its own search solves `t = 9, 17`,
stalls at `t ≥ 21`, and reaches at most `t = 41` (order 164) — **16× below the smallest
target**. At the four targets it left residuals of 4193, 5436, 5852 and 7092 against a
required 0.

**No matrix was found or fabricated at any of the four orders.**

## SAT/CP at 599: feasible formulation, infeasible size

A clean encoding of the Williamson problem at `n = 599`: 1,200 free `±1` variables (300 per
sequence), 299 autocorrelation equalities (symmetry halves the 598 to 299), plus the
row-sum condition. The 28-profile cut reduces to fixing four weights.

**Calibration, and the ceiling it establishes.**

| `v` | 7 | 13 | 21 | 25 | 31 |
|---|---|---|---|---|---|
| status | 0.03 s | 0.02 s | 28.6 s | 12.9 s | **timeout** |

Largest solved `v = 25`, and the agent flagged that even 25 is seed-sensitive (the same
multiset exceeded 120 s under a different seed). `v = 31` produced only timeouts across
CP-SAT and CaDiCaL. **I verified the order-100 solution myself**: the four 13-bit rows
expand to symmetric length-25 sequences with row sums `(1,5,5,7)`, `ΣAᵢ² = 100·I`, and the
assembled 100×100 matrix satisfies `HHᵀ = 100·I` exactly.

**The gap, quantified.** Free space at `v = 599` is `2^1200 ≈ 10^361`; at `v = 25` it is
`2^52 ≈ 10^16`. The target is `10^345.6` times larger. The row-sum cut removes only
`2^23.2` — real but negligible, since a random sequence already concentrates near
`w ≈ O(√v)`. A 180-second run at 599 produced 219 conflicts and essentially no progress.
**SAT/CP cannot reach this; any existence proof must be constructive or recursive.**

## Base sequences: a notation correction and a sharp feasibility window

**Correction to the archive reading.** `math74`'s `B(n,k)` denotes *bordered
B-sequences* — order `4(n+k)` — **not** Đoković's base sequences `BS(m,n)`. My earlier note
gave the order formula correctly but the object's identity was ambiguous, and an agent read
it as `BS(166,1)`. That reading is impossible: the `λ`-condition forces
`(ΣA₁)² + (ΣA₂)² = 332`, i.e. `83` as a sum of two squares, and `83 ≡ 3 (mod 4)`. I
checked this — `332/4 = 83`, and `83 ≡ 3 (mod 4)` is never a sum of two squares. So
`668 = G(B(166,1))` says nothing about `BS(166,1)`, and consistently 668 stayed open until
August 2026 and was settled another way.

**The object for 2396 is `BS(m,n)` with `m + n = 599`**, since a base-sequence quadruple
yields a T-sequence of length `m+n`, hence a Hadamard matrix of order `4(m+n) = 2396`.

**Đoković's theorem narrows the search to exactly 100 pairs.** He proved `BS(m,n) = ∅`
when `m ≥ 2n` (with `n > 1`), and `BS(2n−1, n) = ∅` for odd `n > 1`. With `m ≥ n` and
`m + n = 599` odd, `m ≥ 2n` means `n ≤ 199`, so **`n ≤ 199` is impossible**. `n = 0` fails
mod 8; `n = 1` fails since `299 = 13·23` is not a sum of two squares. Conversely every
`n ∈ [200, 299]` satisfies the `λ`-condition at `z = ±1, i, ω`. So the locally feasible
pairs are exactly

    (m, n) = (599 − k, k),  k = 200, …, 299   — 100 pairs, no known obstruction

**Search status.** `k = 299` is `BS(300,299)`, the base-sequence conjecture `BS(n+1,n)`
known only to `n ≤ 43`; `k = 200` is the Turyn-type family `TT(200)`, known only for even
`n ≤ 46`. Exact MITM is exhaustive only to `m ≈ 11`. The agent's local search solves
`n ≤ 11`, manages `BS(13,12)` only at 60k×5 restarts, and **still fails `BS(23,12)`, which
is known to exist** — so its failure at 299/200 is uninformative, and it said so. Target
runs stalled at energies 9300 and 20008 against a required 0.

## A second T-sequence search, calibrated to n ≈ 20

An independent implementation of the T-sequence route reached the same conclusion from a
different angle. Its search solves `t = 17, 19` but **fails every `t ∈ [23, 71]`, all of
which are known to admit T-sequences** — so its reach is about `t ≈ 20`, roughly 30× below
the target. At `t = 599` it reached best energy 3,559 against a required 0, including a
2.24-billion-iteration run.

One useful fact it recorded: the T-sequence conjecture is established for all odd
`n < 200` except 67 and primes above 71, so `t = 599` — prime and greater than 71 — sits in
genuinely unproved territory. A length-599 T-sequence would settle order 2396, and nobody
has one.

**All three searches agree**: the formulations are correct and verified at small sizes, and
each stalls roughly 1.5 orders of magnitude short of 599 regardless of encoding.

## Is the archive itself trustworthy?

Everything in this note leans on `math74.com/Hadamard` as the source of truth for which
orders are open. That is only sound if the archive is correct, so an agent audited it.

**Method.** A 91-order sample (3.8% of the table): 55 uniform-random, all 12 recent
additions, and 24 spanning extras. For each, download the PNG, decode it, and check
`AAᵀ = n·I` exactly over the integers.

**Result: 91/91 pass, zero failures.** Every sampled PNG is a genuine Hadamard matrix. The
12 August 2026 entries are all exact and valid — `668 G(B(166,1))`, `716 G(B(178,1))`,
`892 G(A(223))`, `1132 G(A(283))`, `1244 G(A(311))`, `1388 G(B(342,5))`, `1436 G(B(352,7))`,
`1676 G(B(418,1))`, `1772 G(B(442,1))`, `1916 G(B(476,3))`, `1948 G(A(487))`,
`1964 G(A(491))`.

**Construction reproduction.** 68 of the 91 were rebuilt **byte-for-byte identical** to the
archive's matrix — stronger than up-to-equivalence. The 23 not rebuilt all rely on Turyn
`G(T,W)` / `G(TM,W)` / `G(T,M2)` or Miyamoto `M/M2` composition; their PNGs are valid and
their input tables verified, but the composition itself was not re-run.

**Two whole-table checks passed.** Every one of the 2,423 expressions has constructor
arithmetic that yields exactly its listed order, and every stored table satisfies its
defining identity: the 91 T-sets (non-periodic autocorrelation zero, one non-zero per
position), 22 A-sets, 8 B-sets, 6 SK, 5 TM, and all 102 Williamson sets
(`A²+B²+C²+D² = 4nI`).

**No discrepancy was found** — no invalid matrix, no structural difference, no table error.

**One rendering detail worth recording**, because I had it wrong earlier: the PNGs use
uniform `p×p` pixel blocks where `p` is the largest power of two with `n·p ≤ 1024`, not
literally one pixel per entry. For all `n ≤ 1024` — including every order I verified by hand
— that is one pixel per entry, so the earlier checks stand.

**Caveat.** The sample is 3.8%, not exhaustive, and the 23 composition-built orders were
confirmed only at the PNG level. Within that scope the archive is reliable, which is what
the rest of this note assumes.

## Orders 2876 and 2956, and a corrected reading of the congruence condition

An exact meet-in-the-middle attack on `m = 719` and `m = 739`.

**Profile counts, verified here:** `m = 719` has **34** admissible `|r|` multisets and
`m = 739` has **39**, both with `max |r| = 53`. That is consistent with the bound
`|r| ≤ 2√m` — `2√719 ≈ 53.6` — and with the 28 profiles I counted at `m = 599` where
`2√599 ≈ 48.9`.

**A correction to my brief.** I stated `r_i ≡ 3 (mod 4)` as a restriction. It is not one.
Under the normalisation `a_0 = +1`, one has `r_a = 1 + 2S` with `S ≡ (m−1)/2 (mod 2)`, so
`r_a ≡ 3 (mod 4)` whenever `(m−1)/2` is odd — which holds automatically for `m ≡ 3 (mod 4)`,
including 599, 719 and 739. **The congruence is a consequence of the normalisation, not an
independent constraint.** The substantive necessary conditions are only: `r_i` odd,
`|r_i| ≤ m`, `Σr_i² = 4m`, and `w_i = (m+r_i)/2` integral.

That matters for how the searches are read: any agent that filtered on "`r ≡ 3 mod 4`" as a
pruning rule was applying something already guaranteed, not gaining anything.

**Ceiling, measured: v = 27.** The exact method enumerates all `2^{(m−1)/2}` symmetric
sequences and matches complementary pair-autocorrelation sums by hashing. It solves
`m = 7, 13, 21, 25, 27` with every matrix explicitly verified. At `m = 33` the pair table
needs `S = 2^16` sequences and `N ≈ 2.15×10⁹` sums (~34 GB), which is infeasible; CDCL SAT
solved `m = 21` in 29 s but not 25 or 33. **So its ceiling is below 33, and by the round's
own criterion its failure at 719/739 is uninformative** — which it stated rather than
working around.

**I verified the order-108 certificate myself.** The four 14-free-entry rows expand to
symmetric length-27 sequences with row sums `(7,7,−1,3)`; `ΣAᵢ² = 108·I` and the assembled
108×108 matrix satisfies `HHᵀ = 108·I` exactly.

**At the targets:** exact MITM is out of reach (`S = 2^359`, `N ≈ 2^719`), and a 30-second
annealing run reached `F ≈ 1.3×10⁵` against a required 0. No matrix, no nonexistence claim.

## Order 2676 reduces to a 223-order problem — the sharpest target of the round

2676 was the one order where a genuine reduction exists rather than just a search.

**The reduction.** `2676 = 4·223·3`. Cooper–Wallis with T-matrices of order `t` and
Williamson matrices of order `w` gives `H(4tw)`. Since `W(3)` is known — we enumerated the
order-3 Williamson quadruples earlier this round — the target reduces to

    H(2676)  ⟸  T-matrices of order 223,

a **113-variable problem** instead of a 669-order one. I verified the arithmetic. No
published `T(223)` exists: the Cati–Pasechnik database leaves 223 blank and Koukouvinos
(1994) lists it among undecided orders.

**Fourier and weight conditions pass at every character order**, so again no obstruction.
At the trivial character the row sums are odd with `Σrᵢ² = 2676`, giving **43** admissible
multisets — I confirmed that count independently. At order-3 characters the conditions
`ΣSᵢᵣ² = 2676` and `Σrᵢ² = 2676` are jointly satisfiable with an explicit example. At
order-223 characters, Parseval forces `Σwᵢ = 223`, also satisfiable. And `1−ζ₆₆₉` is a unit,
so the order-669 characters add nothing.

**Calibration, in two separate methods.**

| method | solves | fails |
|---|---|---|
| generic T-sequence search | length 25 | length 33 (residual 2) |
| Xia–Xia–Seberry–Qin `6m+1` construction | `m = 6` (`t = 37`) | `m = 13` (`t = 79`), residual 24 |

Both die far below known cases — T-sequences are known at lengths 107, 209 and 641, so a
method that fails at 33 is not measuring the problem.

**Verified pipeline.** `T(37)` combined with `W(3)` produced an explicit 444×444 matrix with
`HHᵀ = 444·I` exactly, so the Cooper–Wallis plug-in works end to end.

**But the target is still out of reach.** `t = 223` is 6× beyond the last solved `m = 6` in
the structured construction and 8.5× beyond the last calibration failure. The missing
ingredient is a genuine `T(223)`, not an implementation detail. No matrix at 2676, and no
nonexistence claim.

**Why this matters for the round as a whole.** It is the only case where a different
question was found to be the right one — not "search at 669" but "search at 223." That is
what a genuine reduction buys, and it is the one thread here that could plausibly be
picked up by someone with more compute than we have.

## The deepest search: v = 37, and why the Paley construction misses by exactly one

The most thorough attack on 599 reached the largest verified size of the round and found
the sharpest structural explanation for why the order is hard.

**Calibration: v = 37 is solved, and it is exact.** Meet-in-the-middle, exhaustive within a
fixed row-sum weight class:

| `v` | 31 | 33 | 37 | 39 |
|---|---|---|---|---|
| time | 0.8 s | 4.3 s | 64 s | **22.9 GB, stopped** |

Each solution was verified by building the `4v×4v` Williamson array and checking
`HHᵀ = 4v·I` in exact integers. The 39 run needed 2.86×10⁹ fingerprints (22.9 GB) and hit
swap, so **36 GB of RAM caps this implementation at 37** — a resource limit, stated as one.
The agent also disclosed that for `v = 33, 37` the weight class was fixed from the archived
solution's row sums (one of 4 and 5 admissible classes); within that class the search is
exhaustive. That is the right level of disclosure for a calibration.

**I verified the order-148 certificate myself**: four symmetric length-37 sequences with row
sums `(11,3,3,3)`, `ΣAᵢ² = 148·I`, and `HHᵀ = 148·I` exactly.

**It also verified the archive's entire Williamson table** — all 102 quadruples, block sizes
1–811, including building the full 3244×3244 matrix for `v = 811` and checking
`HHᵀ = 4·811·I` with zero error. That is an independent confirmation of the archive audit
from the matrix side.

**The 599 run is uninformative, and it says so**: 593 million state evaluations, best
residual 199,104, coverage `10⁻³⁵²·⁵`. Its own calibration fails at `v = 33` where solutions
are known.

### The Paley near-miss

This is the most useful thing in the report. The Paley difference set `(599, 299, 149)` —
which exists because `599 ≡ 3 (mod 4)` — gives a natural `±1` sequence, and four shifted
copies give autocorrelation `−1` off peak, close to the `0` that Williamson needs.

What kills it is visible in the Fourier domain. I computed the character sums directly: at
**every** nontrivial character,

    |λ(χ)|² = 600,   so four shifted rows give 4·600 = 2400,

against the `2396` required. A **uniform defect of exactly 4** — one per sequence — offset
by a deficit at the trivial character, which is precisely the weight condition.

I verified this at `t = 1, 2, 3, 7` and got `600.000000` each time.

So the natural construction for `599` is off by exactly one per row, at every character.
That is not a small technicality — it is the reason this order resisted every classical
route, and it explains why the successful 668 case needed a genuine search rather than a
formula. The Paley set is the right shape with the wrong constant.

## Where local search actually stops

The last agent quantified the frontier rather than reporting a single negative, which is
the most useful form the answer could take.

| `v` | 7 | 13 | 21 | 25 | 29 | 33 | 37 | 45 | 49 | 61 |
|---|---|---|---|---|---|---|---|---|---|---|
| runs solved | 14/14 | 14/14 | 14/14 | 14/14 | 6/14 | 1/21 | 0/16 | 0/14 | 0/14 | 0/14 |

Its answer to "how far does this method actually reach": **`v = 25` reliably (every run),
`v = 29` with a 14-run portfolio, `v = 33` sporadically, nothing at 37 or above.** All the
listed orders are known to admit Williamson matrices — the nonexistent odd orders below 65
are 35, 47, 53 and 59, none of which appears — so every failure at 37+ is a method failure,
not a mathematical one.

It also diagnosed the barrier: recurrent best states have two independent non-zero
correlations of `±4` giving `D = 64`, and from such a state at `v = 33` **all 68 one-flip
and 2,278 two-flip neighbours have `D ≥ 448`**, with 20,000 sampled three-flips at `D ≥ 480`.
A two-defect local minimum with no escape at depth 2. And it checked that row-sum class
coverage is *not* the obstacle — at `v = 45, 49, 61` every feasible class was visited.

**I verified its order-132 solution myself**: row sums `(5,5,1,9)`, `ΣAᵢ² = 132·I`,
`HHᵀ = 132·I` exactly.

At `v = 599` it reached `D = 157,216` against a required 0, covering 100% of the 28
inequivalent weight classes. Its own conclusion: a scaling failure of the method, not
evidence about existence.

---

# Round-up

Twenty agents, twenty reports. **No matrix, no closed order, no progress on 2396 itself.**
That was the stated expectation and it held.

What the round did establish, in order of significance:

**1. The classical toolkit is provably exhausted.** Three independent arguments close every
elementary route: no order `≡ 4 (mod 8)` above 4 is ever a Kronecker product (78 of 79 are
therefore permanently inert); conference and skew-Hadamard routes fail by parity for all 79;
and a systematic sweep of twelve further families — Paley I/II, T-sequences, Miyamoto,
Yamada, Seberry–Yamada, CHK, CG, DG, CY, KW, AG — returned zero hits. This is stronger than
"these orders are open": it says why.

**2. No obstruction exists anywhere.** Row-sum conditions, Fourier conditions at every
character, the SDS λ-condition, and the ramification structure of `Z[C₅₉₉]` are all
simultaneously satisfiable. So there is no shortcut proof of impossibility either, and any
progress must be constructive.

**3. The object is pinned exactly.** Order 2396 needs a Legendre pair of length 1197 or a
Legendre quadruple of length 598, equivalently the supplementary difference set
`SDS 4-{598; 298,299,299,299; 596}`. The 2026 method was reconstructed from the Lean
formalisation and validated by rebuilding order 668 and checking `HHᵀ = 668·I`.

**4. The sharpest explanation of the difficulty.** The Paley difference set `(599,299,149)`
is off by exactly one per row at every nontrivial character — `|λ|² = 600` against the
required 599. The right shape with the wrong constant, which is why no formula works and a
search is unavoidable.

**5. One genuine reduction.** `2676 = 4·223·3` with `W(3)` known collapses order 2676 to
`T`-matrices of order 223 — a 113-variable problem instead of a 669-order one. This is the
single thread I would hand to anyone with more compute.

**6. The frontier is measured, not guessed.** Every search calibrated itself against known
cases. Exact meet-in-the-middle reaches `v = 37` (RAM-capped); local search reaches 25
reliably and 33 sporadically; SAT/CP reaches 25. All agree that 599 is 1.5–2 orders of
magnitude beyond reach with these methods, and none of them mistakes that for a theorem.

### Corrections to premises I supplied

| I asserted | Actually | Caught by |
|---|---|---|
| conference(m) gives `H(m+1)` | `H(2m)`; `m+1` is odd and impossible | conference agent |
| `r ≡ 3 (mod 4)` is a restriction | automatic when `m ≡ 3 (mod 4)` | 2876/2956 agent |
| archive `B(n,k)` = Djoković base sequences | *bordered* B-sequences; `BS(166,1)` is impossible | base-sequence agent |
| archive covers 2421/2502, 81 open | 2423/2502, 79 open | archive audit |

Plus one dispute between two agents — 26 versus 28 admissible weight profiles at 599 — which
I adjudicated by enumeration: **28** is correct, and a search that fixed its classes from the
26-list was exploring a space missing two valid profiles.

### The honest verdict on order 2396

It is not blocked. Every route that could have been closed by argument has been closed, every
necessary condition is satisfiable, and the object is specified exactly. What remains is a
search over roughly `2^2392` with no exploitable structure, where the best calibrated methods
reach `v ≈ 37`. That is a statement about the state of the art and the compute available, not
about the existence of the matrix — which the Hadamard conjecture says exists.

The single most promising next step is not at 599 at all: it is `T(223)` for order 2676.
