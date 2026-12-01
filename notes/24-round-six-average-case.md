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

## Isogenies: a proved polynomial-time break of SIDH, and what survives

This is the cleanest case in the catalogue of a structure being *fully* consumed: the attack is no
longer heuristic at all, at the cost of a large constant.

### SIDH/SIKE

**The leak.** SIDH publishes `φ(P_B), φ(Q_B)`, the images of the `2^a`-torsion basis under the
secret odd-degree isogeny `φ : E₀ → E_A`.  Since `gcd(2^a, deg φ) = 1`, `φ|E₀[2^a]` is an
isomorphism, so the public key hands over the full action of `φ` on `2^a`-torsion.

**The attack.** Castryck–Decru feed that into **Kani's reducibility criterion**: the graph
`{(P, φ(P))} ⊂ E₀[N] × E_A[N]` supplies the kernel of an `(N,N)`-isogeny between abelian surfaces,
realised as a chain of Richelot `(2,2)`-isogenies.  A splitting test — does the image surface factor
as a product of elliptic curves? — descends to `φ`.  The auxiliary isogeny comes from the known
non-scalar endomorphism of `y² = x³ + x` when `a = a₁² + 4a₂²`.

**Variants and their strength.**

| result | assumption | complexity |
|---|---|---|
| Castryck–Decru (ePrint 2022/975; EUROCRYPT 2023) | `End(E₀)` known | heuristic, very fast |
| Maino–Martindale (2022/1026) | drops `End(E₀)` via smooth-degree `γ` | `L(1/2)` |
| Robert (2022/1038; EUROCRYPT 2023) | arbitrary `E₀`, theta coordinates | **proved polynomial**, constant exponential in dimension 8 |

Kani's criterion and the pairing/torsion algebra are theorems; only CD's *runtime* is heuristic.

**The record.** SIKEp434 (NIST level 1) fell in about **10 minutes on one core** (final Magma;
the initial preprint reported ~62 min on a Xeon E5-2630v2).  p503/610/751: initially ~2h19m / 8h15m
/ 20h37m, improved to ~20m / 55m / 3h15m; Microsoft's IKEp217 in under 5 minutes.  SIKE was a NIST
4th-round KEM candidate until August 2022; the team then declared SIDH/SIKE insecure and NIST
dropped it.  This is the strongest kind of negative result in the notes: a proved polynomial-time
attack on a deployed parameter family.

### CSIDH / CSURF

Nothing transfers.  The secret isogeny is not published, and the class-group action is commutative,
so Kani's criterion has no input.

* **Classical:** `|Cl| ≈ √p`, so BSGS / meet-in-the-middle gives `O(√|Cl|) = O(p^{1/4})` — about
  `2^128` for CSIDH-512.  **No subexponential classical attack is known.**
* **Quantum:** Childs–Jao–Soukharev reduce to an abelian hidden shift; Kuperberg's algorithm is
  `L[1/2, √2]` with large constants and memory.  Peikert (ePrint 2019/721; EUROCRYPT 2020) gives
  CSIDH-512 at about `2^16` quantum evaluations, `2^40` bits of quantumly accessible classical
  memory, and `< 2^64` T-gates under a best-case evaluation cost — below NIST level 1.  CSIDH-1024
  and -1792 also fall below level 1 except near high MAXDEPTH.  Restoring 128-bit quantum security
  needs `p ≈ 4096` bits.  Bonnetain–Schrottenloher (2018/537) give `≈ 2^{1.8√log N}` queries.
* CSURF (2019/1404), the `p ≡ 3 mod 4` surface analogue, has the same class group and security and
  is ~5.7% faster at 512 bits.

### What the toy code verified

Stdlib-only exact arithmetic over `F_{p²}`, `y² = x³ + x`, `p = 11, 107, 431`:

| check | result |
|---|---|
| supersingular vertices | `V = 2, 10, 37 = ⌊p/12⌋ + 2` |
| `2`-graph / `3`-graph | 3-regular / 4-regular (`6/30/111`, `8/40/148` directed edges) |
| connectedness, symmetry | true at every `p`, same vertex set |
| mass formula `Σ 1/|Aut(j)| = (p−1)/24` | `5/12, 53/12, 215/12` — matches |
| length-2 walks | `9V` exactly |
| Vélu formulas | independently checked: homomorphism, on-curve, `2`-isogeny `y² = x³ − 4Ax` |

SIDH at `(a,b) = (2,1), (2,3), (4,3)`: both shared secrets agree (`p=107`: `j = 74+57i`;
`p=431`: `j = 190+87i`), and key recovery **from the public key alone** is unique — Alice's
`3^b`-isogeny has 4/36/36 cyclic candidates with distinct signatures and exactly one match; Bob's
`2^a`-isogeny 6/6/24, likewise.  The recovered kernel equals the true kernel, the codomain `j` equals
the public `j`, and the published images are reproduced.

The Kani input was checked directly: `φ|E₀[2^a]` is an anti-isometry iff `2^a | 1 + deg φ`.  At
`p = 11, 107` it is isotropic (`4 | 4`, `4 | 28`) and the public subgroup is maximal isotropic; at
`p = 431` (`N = 16`, `1+27 ≡ 12 mod 16`) the naive input has order `N² = 256` but is **not**
isotropic — exactly the case where CD's auxiliary isogeny is required.  That is a clean
demonstration that the naive Kani construction does not suffice in general.

**Limits.**  No genus-2/Richelot/theta machinery: the surface `(E₀ × E_A)/H`, the Richelot chain and
the splitting test are not constructed, so polynomial time is **not** demonstrated.  Recovery is
exhaustive over the `l^e` cyclic subgroups (36/24 here), not `poly(log p)`.  SIKE timings are from
the literature, not reproduced.  The surface-splitting-to-`φ` step and Robert's dimension-8
construction remain unverified here.

## Code-based cryptography: "subexponential" is a statement about the parameters

The literature calls information-set decoding (ISD) subexponential. That is right for some
parameter families and wrong as a statement about the algorithm, and the distinction matters for
what McEliece's security claim actually rests on.

### The exponents

Write the cost as `2^{c n}` and drop constants.  For fixed rate `R ∈ (0,1)` and relative error
weight `τ = t/n > 0`:

| algorithm | `R = ½, τ = .05` | `R = .780, τ = .01835` | max over rate, half-GV | max, full-GV |
|---|---|---|---|---|
| Prange (1962) | .0519 | .0410 | .0576 | .1208 |
| Stern (1989) | .0503 | .0391 | .0557 | .1167 |
| MMT (2011) | — | — | .0537 | .1116 |
| BJMM (2012) | — | — | .0494 | .1019 |
| May–Ozerov (2015) | — | — | .0473 | .0970 |

The first two columns were recomputed here from the entropy formulas and agree with published
maxima to ±0.0001 (e.g. Both–May give `2^{2n/21} = .0952` on the full-GV line).  The MMT/BJMM/MO
entries are quoted, not recomputed: an attempted MMT closed form gave .0432 against the published
.0537 and was discarded.

Finite-`n` effective exponents from concrete estimates: at `R ≈ ½` (1024, 524, 50), Stern .0543,
MMT .0535, BJMM .0517 (Hamdaoui–Sendrier, ePrint 2013/162); at `R = .780` (`n = 3488`), BJMM .0407,
MO .0404, BM .0409 (Esser–Bellini, ePrint 2021/1243).

### Proved versus heuristic

Each entry is a **proved upper bound on expected work for that algorithm**.  The success probability
of an ISD iteration is combinatorial and code-independent, so no randomness assumption about the
code is needed.  None is a lower bound on decoding: "this is the best attack", and hence the security
claim, is heuristic.  Finiasz–Sendrier (ASIACRYPT 2009) lower-bound only idealised ISD models, not
decoding in general.

Berlekamp–McEliece–van Tilborg (IEEE IT 24(3):384–386, 1978) prove maximum-likelihood/syndrome
decoding **NP-complete**.  That excludes polynomial time only; it says nothing about `2^{o(n)}`, it is
worst-case, and it therefore does not establish average-case hardness of random or Goppa codes —
which is what McEliece actually assumes.

### The terminology verdict

**For fixed `R ∈ (0,1)` and `τ > 0`, ISD is `2^{Θ(n)}`**: exponential with a constant `c ∈ (0,1)`.
No `2^{o(n)}` algorithm is known for decoding a random linear code at constant rate and constant
relative weight.  `2^{0.05n}` has `c = 0.05 ↛ 0`, so it is not subexponential — "exponentially many
operations with a small constant" is still exponential.

**But it is subexponential for McEliece's parameter family.**  There `k = (R + o(1))n` and
`t = (1 − R + o(1)) n / log₂ n = o(n)`, and Prange and all known variants cost

```
(1/(1−R)^{1−R} + o(1))^{n/log₂ n} = 2^{Θ(n/log n)} = 2^{o(n)}
```

(Canto Torres–Sendrier, PQCrypto 2016; Classic McEliece security guide, 2022-10-23, §3.4).  The
`2^{0.0473n}` numbers above are at `t = Θ(n)`, a different regime.  **The word "subexponential"
describes the scaling of `t`, not the algorithm.**

### Empirical check

Uniform random parity-check codes with planted errors, 800 instances, `k = n/2`, `t = n/16`:

| `n` | Prange trials (exact prediction) | Stern trials | valid / match |
|---|---|---|---|
| 32 | 14.2 (14.31) | 7.4 | 1.00 / 0.998 |
| 48 | 28.3 (29.59) | 15.1 | 1.00 / 1.00 |
| 64 | 62.3 (61.18) | 29.1 | 1.00 / 1.00 |

I re-ran `experiment.py` and got these numbers exactly; fitted slopes `log₂(trials)/n` are 0.06675
(Prange) against theory 0.06551, and 0.06158 (Stern) against 0.06326 — gaps of `+0.0012` and
`−0.0017`.  The bit-operation slopes are about `2c`, because `k³` elimination dominates at `n ≤ 64`;
they are not the exponent.

### The McEliece parameter check

`mceliece348864`: `n = 3488`, `k = 2720`, `t = 64` (`R = .780`, `τ = .01835`).  NIST Category 1
(AES-128) is `2^143` bit operations.  Esser–Bellini's log₂ costs at zero memory: Prange 173.4,
Stern 151.4, BJMM 141.9, MO 140.8, BM 142.7; with memory `1/3`, MO 156.4; with `1/2`, MO 158.6.

The best published figure (MO, free memory) is `2^140.8` — 2.2 bits *below* `2^143`, but 12.8 bits
above the claimed 128-bit level.  Charging memory puts it 13.4–15.6 bits above `2^143`
(CryptAttackTester: `2^150.59`).  **The 2.2-bit shortfall is a cost-model artefact, not a break.**
Asymptotically Prange is `2^142.8` and Stern `2^136.3` at these parameters; BJMM/MO gain only about
2 bits in `c·n`, so the concrete 32.6-bit Prange-to-MO gap is polynomial overhead — consistent with
the security guide's statement that the improvements vanish for McEliece.

**Not verified here.**  DJK (2003) and Minder–Shokrollahi (EUROCRYPT 2007) show no distinct leading
exponent at either point and are treated as structural.  BJMM was not implemented.  The MMT/BJMM/MO
exponents are quoted from the literature.  Disputed 2026 structural-attack preprints claiming
`~2^114–2^127` were excluded.

## Multivariate quadratics: the false polynomial claim, and what replaced it

MQ over GF(2) is NP-complete (Garey–Johnson, problem AN9, attributed to Fraenkel–Yesha).  The
algebraic-attack literature on it contains the clearest example in this catalogue of a *published
polynomial-time claim that was wrong for a structural reason*, and the corrected statement is worth
recording exactly.

### The corrected complexity

For boolean MQ (`x_i² = x_i`), let `C = (m+n)/n`, counting the field equations.  The semi-regular
degree of regularity is

```
d_reg ≈ (C − 1/2 − √(C(C−1))) n
```

(Bardet–Faugère–Salvy–Yang, MEGA 2005; INRIA RR-5049 gives `0.09n` at `m = n`).  XL, F4 and F5 all
terminate at `d_reg`; the cost is `O(N^ω)` with `N = Σ_{k ≤ d_reg} C(n,k) ≈ 2^{H(d_reg/n)n}`, or
`O(N²·nnz)` with Wiedemann.

| `m` | `d_reg/n` | `N` | cost |
|---|---|---|---|
| `n` | 0.086 | `2^{0.42n}` | `2^{0.87n}` |
| `n+2` | 0.086 | `2^{0.42n}` | `2^{0.87n}` |
| `2n` | 0.0505 | `2^{0.29n}` | `2^{0.58n}` |
| `εn²` | `O(1)` | poly | `n^{O(1/√ε)}` |

The `0.87n` uses `ω = 2` / sparse algebra; with `ω = 2.376` the square exponent is about `1.00n`.
Semi-regularity itself is **unproved for all `n` over GF(2)**.

Best known: Dinur (SODA 2021, arXiv:2005.04800) gives `2^{0.6943n}` worst-case; BFSY (J. Complexity
2013) `2^{0.792n}` expected under the heuristic; Yang–Chen's XL variant `2^{0.875n}`.

### The false claim and its refutation

**Courtois–Klimov–Patarin–Shamir** (EUROCRYPT 2000, LNCS 1807, 392–407) claimed two things.  First,
for `m ≥ εn²`, XL is polynomial — roughly `n^{O(1/√ε)}`.  That one is essentially right: the table's
last row.  Second, when `m` exceeds `n` by a slowly growing amount, XL is **subexponential**: they
derived `D ≈ √n` from `m ≥ n²/(D(D−1))`, assuming the generated equations are independent.

**Ars–Faugère–Imai–Kawazoe–Sugita** (ASIACRYPT 2004, LNCS 3329, 338–353; INRIA RR-5251) showed XL
is a redundant variant of F4, that over GF(2) its termination degree is governed by `d_reg` (the
least `D` such that the leading-term ideal contains every degree-`D` monomial — the first
non-positive coefficient of the Hilbert series), and that **the generated equations are dependent**.
In the non-boolean affine model `n = 128, m = 130`, XL reached `D = 66` against F5's 61 — about
`n/2`, not `√n`.  Corrected: `D = Θ(n)` for `m = n + O(1)`, hence exponential; only `m = Ω(n²)`
gives constant `d_reg` and polynomial cost.

### What the toy implementation shows

Boolean XL over GF(2) with exact bitsets, full degree-`D` matrix, triangular extraction and
substitution verification, brute force via `2^n` truth tables; 3 seeds per `(n,m)`, `n = 8..16`,
`m ∈ {n, n+2, 2n}`.  I re-ran it: all 15 instances match brute force.

| `n` | XL degree at `m = n, n+2, 2n` |
|---|---|
| 8 | 4, 3, 3 |
| 10 | 4, 4, 3 |
| 12 | 4, 4, 3 |
| 14 | 5, 4, 4 |
| 16 | 5, 5, 4 |

Degrees were seed-stable.  At `n = 16, m = 16`: `D = 5`, 6884 columns, 11152 rows, rank 6883, two
solutions.  Rank/rows is 0.55–0.62 at `n = 16`: **about 40% of the generated equations are
dependent**, so the independence premise of the CKKPS argument is false at every size tested.  The
first-non-positive Hilbert-series `d_reg` equalled the observed `D` or `D−1` in all 15 cases.

The toy data do not refute the naive counting heuristic — at `n ≤ 16`, `d_reg ≈ √n` numerically
(`n = 16`: 5 against 4).  The asymptotic refutation is elsewhere: `d_reg(128,128) = 17` against
`√128 ≈ 11.3`, and `d_reg(128,130) = 17`, so `m = n+2` does not help; the non-boolean `n = 128,
m = 130` case has `D = 66` against 11.3.  That is the shape of the error: a finite-`n` coincidence
extrapolated to an asymptotic claim.

### Status

**No subexponential algorithm for random MQ is known.**  Every structural scheme, however, has
fallen to structure-specific attacks:

* HFE: broken (Kipnis–Shamir; Faugère–Joux); all HFE signature variants (Tao–Petzoldt–Ding, CRYPTO
  2021, ePrint 2020/1424).
* GeMSS (HFEv−): broken for its submitted parameters by the same MinRank attack, complexity
  `O(C(n+d+v+1, d+1)^ω)`; reported GeMSS128 at 118 bits against the 143 required — specific
  parameters, not all of HFEv−.
* Rainbow: broken by Beullens (CRYPTO 2022, ePrint 2022/214) — SL1 key recovery in about 53 hours on
  a laptop, roughly `2^66` operations, exploiting nested oil subspaces; all NIST parameter sets.
* UOV: no polynomial key-recovery attack known; UOV/MAYO/QR-UOV/SNOVA advanced to the NIST
  additional-signature round 3 (NIST IR 8610, 2026).

The lesson is the catalogue's thesis in its sharpest form: **structure supplies an efficient trapdoor
and simultaneously supplies the low-dimensional invariant a MinRank or differential attack needs.**
Rainbow's break is not a generic MQ algorithm — random MQ remains exponential — but generic hardness
does not transfer to structured instances, so a scheme's security has to be argued against attacks
that know its structure.

**Not verified here.**  Rainbow's `2^66` is from secondary reporting (the abstract confirms the 53
hours, SL1 and all parameter sets).  The GeMSS bit figures come from talk slides; the paper and the
attack complexity were checked, not the table.  The `m = 2n` exponent is a substitution into BFSY,
not a separately tabulated result.  The `0.09n` constant is asymptotic and untested at `n ≤ 16`.  The
AFIKS `n = 128` example is from an RR-5251 search snippet; the PDF text was garbled, so the table was
not read directly.
