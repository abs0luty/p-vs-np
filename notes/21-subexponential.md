# 21 — Factoring and discrete log: what "subexponential" actually covers

Round five, taking up a different question from P vs NP: the exact complexity landscape for
factoring and discrete logarithm, including the one corner that already escaped
subexponential time entirely.

---

## The landscape, precisely

| problem | best classical | status of the bound |
|---|---|---|
| factoring `N` | GNFS, `L_N[1/3, (64/9)^{1/3} ≈ 1.923]` | heuristic |
| factoring `a^k ± b^k` | SNFS, `L_N[1/3, (32/9)^{1/3} ≈ 1.526]` | heuristic, special forms only |
| DLP over `F_p` | `L_p[1/3, 1.923]` | heuristic |
| **DLP over `F_{q}`, `q = p^n`, small `p`** | **quasi-polynomial** | **proved** (BGJT 2014, Joux 2013) |
| ECDLP | `Θ(√p)` | proved optimal in the generic model |
| factoring given half the bits of `p` | polynomial | proved (Coppersmith 1996) |

`L_N[α, c] = exp((c + o(1))(ln N)^α (ln ln N)^{1−α})`. The distinction between `α = 1/3`
and `α = 0` is the whole story: quasi-polynomial is `α = 0` in this notation, i.e.
`exp(O((log N)^{something small}))` — not polynomial, but categorically below `L[1/3]`.

**The one genuinely striking entry is the binary-field DLP.** It collapsed from subexponential
to quasi-polynomial in 2013–2014 because the field representation of `F_{p^n}` with small `p`
supplies many small-degree subfields and hence many small relations. Prime fields have no
such structure. There is no analogue for factoring, and there is no reason to expect one.

---

## Shor's algorithm: what it actually does, and what it does not prove

These notes are about classical algorithms, but the quantum comparison sharpens what the
classical obstacle is.

**Mechanism.** Factoring reduces to order finding: for random `a`, if `gcd(a,N) > 1` we are
done; otherwise with `r = ord_N(a)`, if `r` is even and `a^{r/2} ≢ −1 (mod N)` then
`gcd(a^{r/2} ± 1, N)` splits `N`. At least half of all `a` work. Order finding is done by
preparing a uniform superposition over `x`, computing `a^x mod N` (which entangles the
registers), and applying the QFT to the first register — after which measuring gives
`y ≈ jQ/r` and continued fractions recover `r`. DLP follows the same way with two registers
and the relation `u + vx ≡ 0 (mod r)`.

**The obstacle, stated exactly.** The QFT acts on `Q = 2^m` amplitudes. Classically storing
or applying it costs `Ω(Q)`, exponentially more than the `O(m²)` gates on `m` qubits. The
state entering it is entangled, and the period is read out only through interference among
exponentially many amplitudes. No known classical method reproduces that interference without
materialising them.

**But nothing proves it impossible.** This is the point worth keeping:

- There is **no unconditional lower bound** against classical polynomial-time factoring.
- `FACTORING ∈ NP ∩ coNP` (Pratt 1975). So if factoring were NP-complete, `NP = coNP` would
  follow — which constrains *route*, not *difficulty*.
- Proving factoring `∉ P` would prove `BQP ≠ P`, which is open.
- Oracle separations (Bennett–Bernstein–Brassard–Vazirani 1997) do **not** apply: factoring is
  a fixed function and does not relativise.
- The black-box `Ω(√N)` period-finding bound does **not** transfer either, because the periodic
  function here is efficiently computable — and index calculus exploits exactly that.
- `BQP` is not known to be classically simulable (`BQP ⊆ P/poly ⟹ PH` collapses, Adleman–
  DeMarrais–Huang 1997), but that concerns all of `BQP`, not factoring specifically.

So Shor is a real exponential speedup with **no known impossibility barrier underneath it** —
unlike P vs NP, where three barriers are known. That asymmetry is the honest answer to "could
classical factoring be polynomial?": nobody knows, and unlike P vs NP there isn't even a
barrier theorem to point at.

---

## The catalogue of structural speedups

Every classical result below `L[1/3]` exploits a *representation*, a *smoothness*, or a
*special form*. Nothing exploits the problem generically.

| attack | condition | cost |
|---|---|---|
| Pohlig–Hellman (1978) | `ord` factors into small primes | `O(Σ eᵢ(√pᵢ + log n))` |
| baby-step giant-step (Shanks 1971) | none | `O(√r)` |
| Pollard rho (1978) | none | `O(√r)` |
| Pollard `p−1` (1974) | `p−1` smooth | polynomial in the smoothness bound |
| Williams `p+1` (1982) | `p+1` smooth | as above |
| ECM (Lenstra 1987) | — | `L_p[1/2, √2]` per factor `p` |
| index calculus (Adleman 1979) | a representation | `L[1/2]` |
| NFS (Gordon, Schirokauer, Adleman–DeMarrais 1993) | integer representation | `L[1/3]` |
| function field sieve | small characteristic | quasi-polynomial |
| Coppersmith (1996) | half the bits of `p` | polynomial |

**The unifying statement:** each needs a representation, a smoothness property, or a special
form. A generic modulus with a large prime factor, and a generic group order with a large prime
factor, defeat all of them. Miller (1976) showed order finding is classically polynomial-time
equivalent to factoring, so there is no separate order shortcut to be had.

That is why "subexponential is the best we can do" is a statement about *known technique*, not
a theorem — and why the binary-field collapse is the existence proof that the wall can move.

---

## The Anthropic lattice result (30 Nov 2026): the same phenomenon, one decade later

This arrived while these notes were being written, and it is the cleanest illustration of the
pattern above — so it belongs here rather than in a separate file.

**What was published.** Four papers and a Lean 4 formalisation in
`github.com/anthropics/formal-math/tree/main/lattices`. The results were discovered by an
internal research Claude model; the formalisation was written by AI models. 132 main
statements and 190 intermediate statements, checked by Lean's Comparator against an
independent kernel (`nanoda`), resting only on `propext`, `Classical.choice` and `Quot.sound`.
The machine model in `Challenge/Machine.lean` defines **standard `P`, `BPP`, `PSPACE` and
`BQP`** — 63 theorems' worth — which is what makes the formalisation meaningful rather than
self-referential.

**The lead theorem, as stated in Lean.** From `PaperDefs/P01/Cases.lean`:

```lean
def ModuleLWETheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ 1,
    ∀ᶠ n in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Icc (11*rank*noise^2*n) (2^n),
      ForAllButFraction (2^(-(n:ℝ)/(240*rank))) fun A =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2^(c * rank^8 * n.log2^2))
```

So the running time is `2^{c·k⁸·(log n)²}` — **quasi-polynomial in the ring degree `n` for
fixed rank `k`** — solving search Module-LWE with success probability `1 − 2^{−n/(240k)}` for
all but a vanishing fraction of matrices. Companion results extend to Module-SIS, approximate
SVP/SIVP/CVP within a linear factor, and rank-two NTRU key recovery.

**Why it does not break anything deployed.** ML-KEM and ML-DSA **fix `n = 256` and scale
security by raising the rank `k`** — and the exponent here is `k⁸`, so the attack explodes
precisely where practice sits. CIRG (a 21-member review panel including Boneh, Green, Peikert
and Vaikuntanathan) estimated that even `2^1000` quantum operations fall far short of the
attack cost at ML-KEM-512 and ML-DSA-44, and Anthropic calls it "strictly asymptotic and
dramatically slower than known attacks at all standardized parameter sizes."

**The structural point, which is why it belongs in this note.** This is the binary-field story
again, in a different branch of cryptography:

| problem | structure | best known |
|---|---|---|
| DLP over `F_p` | none | `L[1/3]` |
| DLP over `F_{2^n}` | small characteristic | **quasi-polynomial** (classical) |
| unstructured LWE / SIS | none | no collapse; companion papers *strengthen* these |
| **Module-LWE / Module-SIS** | **power-of-two cyclotomic rings, polylog rank** | **quasi-polynomial** (quantum) |

In both cases the collapse is driven by structure — many subfields in the finite-field case,
canonical filtrations over `Z[x]/(xⁿ+1)` in the lattice case — and in both cases the
unstructured sibling is unaffected. The lesson generalises: **algebraic structure is what makes
these problems fall, and its absence is what makes them hard.** That is a much sharper
statement than "subexponential is hard", and it is now supported by two independent examples,
one classical and one quantum.

**The honest caveat about provenance.** That the results were found by an AI and formalised by
AI is remarkable and is worth noting, but it is not evidence about correctness either way. The
correctness evidence is the formalisation: 132 statements, independent-kernel-checked, with the
complexity classes defined rather than assumed. That is the strongest form of evidence this
project has encountered in any of the audited claims — and the contrast with the P vs NP
claims in notes 17 and 18, where "Lean-verified" often meant "verified to conclude an axiom",
is the whole point.

---

## Deriving the NFS exponent, and checking where it is fragile

The `1.923` is usually quoted, rarely derived. An agent derived it and identified exactly which
step a sloppy analysis could hide an extra factor in.

**The derivation.** Take degree `d`, `m = ⌊n^{1/d}⌋`, and `f ∈ Z[x]` of degree `d` with
`f(m) ≡ 0 (mod n)` and coefficients bounded by `m`. Sieving `|a|,|b| ≤ A` gives norms

    log Q ≈ log A + (log n)/d,      log F ≈ d log A + (log n)/d.

With `A`, `y` both of the form `L[1/3, ·]`, the Dickman estimate `log ρ(u) ≈ −u log u` trades
off the two sides, and balancing against the factor-base size gives

    α = (3β² + 2/δ) / (6β − δ),

minimised at `δ³ = 3`, `β = α = 2/3^{2/3}`, hence

    **2α = 4/3^{2/3} = (64/9)^{1/3} ≈ 1.9230.**

For SNFS the coefficients are `O(1)` rather than `n^{1/d}`, so the `2/δ` becomes `1/δ`, and the
same optimisation gives `δ³ = 3/2`, `2α = (32/9)^{1/3} ≈ 1.5263`. I verified every constant:
`(64/9)^{1/3} = 1.9229994`, `(32/9)^{1/3} = 1.5262857`, ratio exactly `2^{1/3} = 1.2599`.

**The linear-algebra check, which is where analyses can cheat.** Columns are the factor base,
`N = L[1/3, β]` with `β = c/2` at the optimum; rows are relations, also `≈ N`; each row has
`W = N^{o(1)}` non-zeros. Wiedemann / block Lanczos costs `O(NW) = N^{1+o(1)} = L[1/3, β]`,
which is co-dominant and does not raise the exponent.

But **dense Gaussian elimination would cost `N³ = L[1/3, 3β] = L[1/3, 1.5c] ≈ L[1/3, 2.885]`,
which breaks `1.923` outright.** So the claim is contingent on using a sparse method. Treating
the sieved pairs rather than the factor-base columns as rows, and then applying dense methods,
hides an exponent up to `3c`. This is the specific place a careless analysis goes wrong, and
it is worth checking in any claimed improvement.

**What is heuristic, precisely.** (a) The random-integer model: norms treated as equidistributed
like random integers, with rational and algebraic smoothness independent. Unproved — Dickman
asymptotics are theorems for random integers, not for polynomial values, and the needed range
is far outside any proved smoothness result for polynomial sequences. (b) Polynomial selection:
that typical norms are no smaller than the bound, and that no algorithm systematically reduces
coefficient size. (c) Rank and kernel behaviour, splitting probability, large-prime effects.

**What is proved.** Lee–Venkatesan (arXiv:1805.08873) give an unconditional expected-time
`L[1/3, (64/9)^{1/3} + o(1)]` algorithm for a *randomised* NFS variant — but only to produce
`x² ≡ y² (mod n)`; recovering a factor is conditional on a character conjecture.

**The most interesting correction.** There is no 2020–2026 improvement to the exponent. The
substantive 2020 result is the refined second-order analysis (Le Gluher–Spaenlehauer–Thomé,
ePrint 2020/829), which exhibits a positive correction term `ξ(N) ~ 4 log log log N / (3 log log N)`,
so **the true cost sits slightly *above* 1.923, and the asymptotic only starts converging for
`N > exp(exp(25))`.** That is not an improvement — it is evidence that `1.923` is *optimistic*
at cryptographic sizes. The only constant-level result is Coppersmith's multiple NFS at
`((92 + 26√13)/27)^{1/3} ≈ 1.9019` (I verified 1.90188), generally judged impractical.

The honest summary: `1.923` is a heuristic exponent that is probably slightly too optimistic,
and nobody has improved the `1/3` in over thirty years.

## ECDLP: the one place the bound is measured, not assumed

Elliptic curve DLP is the cleanest case in this whole note, because the generic bound is both
*proved optimal* and *empirically checkable* at small scale.

**Pollard's rho, measured.** An agent implemented rho on `E(F_p)` with a 16-way adding walk and
ran 200 trials per size:

| `n` | 103 | 983 | 10,067 | 100,003 | 1,000,969 |
|---|---|---|---|---|---|
| mean iterations | 12.2 | 40.9 | 127.5 | 389.3 | 1250.2 |
| mean / `√n` | 1.202 | 1.305 | 1.271 | 1.231 | 1.250 |

I recomputed from those numbers: log-log slope **0.5008** (predicted 0.5), and mean/`√n`
averaging 1.251 against the birthday constant `√(π/2) = 1.2533`. 999 of 1000 keys recovered,
and the one miss was a restart-budget exhaustion, never a wrong key. So the `Θ(√n)` claim is
verified numerically, not just cited — which is rare in this note.

**Why it is optimal, and the limit of that.** Shoup (EUROCRYPT 1997), refining Nechaev (1994),
proved that in a **generic group** — elements opaque, only group operations and equality tests
available — DLP requires `Ω(√p)` operations where `p` is the largest prime factor of the group
order. That matches BSGS and rho, so generic complexity is `Θ(√n)`, tight. **It proves no
black-box algorithm beats `√n` — so any faster attack must exploit the concrete representation**
of curve points as field elements saturating a curve equation. Corrigan-Gibbs–Henzinger–Wu
(EUROCRYPT 2026) extend this: algorithms exploiting at most a `δ`-fraction of structure still
need `Ω(min(√q, 1/δ))`, which covers smooth-integer index calculus and weakens as `δ → 0`.

**The weak classes**, each exploiting structure the generic model discards:

| class | condition | consequence |
|---|---|---|
| low embedding degree (MOV; Frey–Rück) | `n \| q^k − 1` for small `k` | ECDLP → DLP in `F_{q^k}`, subexponential |
| anomalous | `#E(F_p) = p` | **polynomial**, `O((log p)³)` bit ops |
| Weil descent | `E/F_{q^n}`, `q` small, `n` composite | `O(q^{2−2/g})` via a genus-`g` variety |

Random ordinary curves have huge embedding degree whp (Balasubramanian–Koblitz 1998), which is
why the attacks do not generalise.

**The 2026 preprint wave, flagged honestly.** Several Oct–Nov 2026 preprints claim conditional
`p^{o(1)}` or subexponential ECDLP. All of them rest on claimed ETH refutations and Boolean
tensor contraction, are unrefereed with only parts Lean-checked, and are galactic: one needs
`log₂log₂ p ≳ 5×10¹¹`, and Dias–Lima (arXiv:2611.00517) show the constants require `n ≳ 10³²`.
**They threaten nothing deployed, and should be treated as unverified until refereed** — this is
the same pattern as every other claimed breakthrough in these notes.

Practical status is unchanged: rho at ~`1.25√n`, parallelisable, remains best for random
prime-order curves. Records stand near 112–116 bits.

## The factoring records moved twice in September 2026

This matters enough to record separately, because the numbers in every textbook table are now
stale.

| date | number | bits | who |
|---|---|---|---|
| Feb 2020 | RSA-250 | 829 | Boudot et al. |
| **3 Sep 2026** | **RSA-260** | **862** | **Eric Lu (Cognition), ~13.5 GPU-years** |
| **19 Sep 2026** | **RSA-896** | **896** (270 digits) | **Stephen A. Weis (Anthropic), with Claude** |

RSA-896 was a Claude-assisted port of CADO-NFS to GPUs, run on scavenged idle capacity — up to
2,048 GPUs over about ten days, roughly **30 GPU-years**. Both factors are 135-digit primes.

**And the framing matters more than the record.** Weis stated it "did not meaningfully improve"
the GNFS runtime and "does not impact the security of deployed RSA-2048 keys." This is
**engineering, not cryptanalysis** — the algorithm is unchanged, the hardware utilisation is
what improved. That is exactly what the `L[1/3, 1.923]` exponent predicts: no asymptotic gain,
just more parallelism.

**The quantitative picture, which is the useful part.** At 2048 bits, changing the constant `c`
by `Δc = 0.1` multiplies the runtime by only about **67×**, and the entire gap from `1.923` to
the SNFS constant `1.526` is about `10⁷×` — still nowhere near enough. Reaching RSA-2048 would
need `c ≈ 1.38` *and* the ~`10¹⁰` practical gap closed. RSA-1024 is estimated at ~1,050
GPU-years; RSA-2048 about a billion times that.

**So the honest reading:** two records fell, both by better engineering, and neither moved the
exponent. The exponent has not moved in thirty years. Anyone extrapolating from RSA-896 to
"RSA is falling" is doing the same arithmetic error the asymptotic constants refute — which is
why the `c ≈ 1.38` figure is worth remembering as the thing that would actually matter.

## SNFS: the criterion, the constant, and why "special prime" is not "weak modulus"

**The criterion, concretely.** SNFS needs a low-degree polynomial with `O(1)` coefficients and
an integer `m ≈ N^{1/d}` with `f(m) ≡ 0 (mod N)`. For `N = a^n ± b` with small `a, b`, and
`d | (n ∓ 1)`, take `m = a^{(n∓1)/d}`; then `m^d ≡ b/a`, so `f(x) = x^d − c` works. Verified on
`2^1277 − 1`: since `6 | 1278`, `m = 2^213` and `f(x) = x^6 − 2` satisfies `f(m) ≡ 0 (mod N)`.

**The constant, and where the `2^{1/3}` comes from.** In NFS the two norms give
`u₁ = log(norm₁)/log B` and `u₂ = log(norm₂)/log B`, and the yield needs `B·ρ(u₁)ρ(u₂) ≳ 1`. For
SNFS the coefficients are `O(1)`, so `u₁ = d` and `u₂ = 1 + n/(dL)`. For GNFS, base-m selection
forces coefficients `≈ N^{1/(d+1)}`, adding a term to **both** `u`s. That coefficient term is
the *entire* difference. Minimising gives

    2(2/3)^{2/3}     = (32/9)^{1/3} ≈ 1.5263   (SNFS)
    2(2√2/3)^{2/3}   = (64/9)^{1/3} ≈ 1.9230   (GNFS)

— both identities verified numerically, with ratio exactly `2^{1/3} = 1.2599`.

**The measurement, and its honest ceiling.** A sieving experiment over 17,543 coprime `(a,b)`
pairs with factor base ≤ 5000:

| bits | SNFS relations | GNFS relations | pairs/relation | algebraic-norm ratio |
|---|---|---|---|---|
| 41 | 414 | 228 | 1.8× | `10^2.31` |
| 59 | 331 | 157 | 2.1× | `10^3.00` |
| 71 | 275 | 66 | 4.2× | `10^3.75` |

The advantage is real and growing. But the agent flagged the ceiling itself: **at 71 bits it is
~4×, not the asymptotic `2^{1/3}` exponent ratio**, which only dominates at large `N`. And it
did not implement the algebraic-square-root stage, so this measures polynomial selection, not
end-to-end SNFS. That is the right scope statement.

**The RSA consequence, which is the useful part.** A random `N = pq` is not special, so **SNFS
does not apply**. Crucially: **a special *prime* does not make `N` special.** If `p` is generated
as `2^k ± c`, then `N` is still a generic modulus and SNFS-on-`N` still fails. The real weakness
is different — entropy and `p ± 1` structure:

> `p = 2^64 + 100023` (N of 126 bits) recovered by 100,024 trial divisions in **15 ms**.
> `p = 2^127 − 1` (a Mersenne prime) with random `q`, `N` of 254 bits, broken by **Williams
> `p+1`** in **0.12 ms** — because `p + 1 = 2^127` is entirely 2-smooth.

That second number is the whole lesson in one line: a 254-bit modulus broken in a tenth of a
millisecond, not because of its size but because one factor was chosen with a smooth neighbour.

## Index calculus at small scale: the data cannot distinguish `L[1/2]` from `L[1/3]`

This is the most honest negative result of the round, and worth recording for its method as much
as its content.

**Discrete log.** Full index calculus with `p−1` factoring, per-prime solving, Hensel lifting and
CRT. 33 instances from `10^4` to `10^14`, every log verified by `pow(g,x,p) == h`, by the known
exponent mod `p−1`, and by independent BSGS. All passed.

Fit: `ln t = −14.48 + 1.594·√(ln p ln ln p)`, `R² = 0.995`. The predicted `L_p[1/2, √2]`
constant is `1.414`; measured `1.594`, which is **12% high at 4.7 SE**.

**Quadratic sieve.** Exact integer sieving, `GF(2)` elimination, `gcd(X±Y, n)`. 55 balanced
semiprimes from 10 to 30 digits, every factor checked by exact product. All passed.

Fit: `c = 0.613 ± 0.062` in `L_n[1/2, c]` — but theory predicts `c = 1`, and restricting to
larger `n` gives `0.752` (`n ≥ 10^18`) then `0.920` (`n ≥ 10^22`). **The measured constant is
below theory and still rising with range.**

**The verdict, which is the point.** A power law fits *slightly better* than `L[1/2]` for both
(`R² = 0.996` for DL, `0.937` for QS), and `L[1/3]` fits nearly as well. The apparent
`L[1/2]` constant is not constant — for DL, `t/L[1/2,√2]` steps from `1.5×10⁻⁶` to `3.1×10⁻⁶`
at `10^10`. And the agent computed what would actually settle it: a factor-2 divergence between
the two models requires `p ≈ 2×10^22` for DL and `n ≈ 10^59` for QS.

**So these experiments do not validate any asymptotic exponent, and the agent said so.** They
confirm the algorithms work and are vastly better than brute force; they cannot distinguish
`L[1/2]` from `L[1/3]` at reachable sizes. That is a much more useful statement than a fitted
line presented as confirmation, and it is the standard the rest of this note should be held to.

---

## A defect found in a published paper: Discrete log lifting

Six 2023–2026 papers were checked. Five compose or are independently corroborated. One contains
two claim-level defects, and the first has an explicit counterexample.

### Viglietta–Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime Powers* (arXiv:2505.07434v2)

**Defect 1: the abstract claims something false.** It says the algorithm "efficiently lifts
[solutions] to a solution modulo `p^k` … for any fixed `k ≥ 1`" — unconditionally. But Theorem 4
promises only "`x ≥ 0` such that `a^x ≡ b (mod p^k)` **or `None` if no such `x` exists**."

A lift need not exist. **Explicit counterexample, verified here:**

> `p = 3`, `a = 8`, `b = 2`, `k = 2`, `x = 1`.
> `8^1 ≡ 2 (mod 3)` ✓ — the hypothesis holds.
> But `8^x mod 9 ∈ {1, 8}` for every `x`: the powers cycle `8, 1, 8, 1, …` and **never equal 2**.

So the algorithm correctly returns `None`, and the abstract's unconditional "lifts it" is false.
**The theorem is fine; the abstract omits the failure case.** That is the mildest possible defect
and still a real one — a reader taking the abstract at face value would believe a false statement.

**Defect 2: an invalid inference for the "factor of 8" claim.** §4 derives the ratio
`4M(2k−1)/M(k)` and then argues: "Since `M(n)` is super-linear … Bach's algorithm should take at
least 8 times longer." But super-linearity gives `M(2k) > 2M(k)`, **not** `M(2k−1) ≥ 2M(k)`.

I checked: at `k = 1` the ratio is exactly `4M(1)/M(1) = 4`, and the abstract's "for any fixed
`k ≥ 1`" therefore fails at `k = 1` **by the paper's own formula**. For `M(n) = n^{1+ε}` and
`k = 2` the ratio is `4·1.5^{1+ε} < 8` whenever `ε < 0.71`. The `≥ 8` conclusion does hold for
`k ≥ 2` with `M = n log n`, but not from the stated hypothesis.

### The five that check out

| paper | claim | verdict |
|---|---|---|
| Umans–Wang (arXiv:2511.10851) | conditional exponent `1/5 → 1/6` | composes: `α≥1−2β` with `α=β=1/3` gives `1/6` |
| Lido (arXiv:2206.10327v2) | quasi-poly DLP small characteristic | composes: `q^{O(log n')} ≤ (log #K)^{O(log log #K)}` |
| Robinson (arXiv:2212.04999v3) | 512-bit `F_{p⁴}` record | corroborated by Guillevic's survey and Al Aswad–Pierrot–Thomé |
| Januszewski–Heinrichs (arXiv:2610.07126) | RSA-155 by GPU SIQS, QS record | 150→155 digits gives 2.31×, matching `L[1/2]`'s predicted 2.39× |
| Hittmeir (arXiv:2611.06427) | square-root speedup, small `q−p` | composes: `C² < C` gives at least a square-root gain |

Two could not be checked: a CRYPTO 2026 ePrint was blocked by Cloudflare, and a
*Designs, Codes and Cryptography* paper is paywalled. No defect is claimed for either.

**The value of this section is the base rate it establishes.** Six papers, one with a real
(if mild) defect and precise counterexample, five clean. That is roughly the hit rate these notes
have found throughout — and it is higher than for the P vs NP claims, which is what you would
expect, since these are technical papers by working cryptographers rather than resolutions of
famous open problems.

---

## Binary-field DLP, and an error of mine about which parameter is bigger

**Correction first.** My brief for this task said prime-field parameters must be *larger* than
binary-field parameters of the same security level. **That is backwards**, and the agent caught
it. If binary-field DLP is *easier*, then binary fields need **larger** parameters for equal
security, not smaller.

**Why binary fields are easier.** Elements of `F_{2^n}` are polynomials of degree below `n` over
`F_2`, so size is degree and smoothness is *polynomial factorization*. There are about `2^d/d`
irreducibles of degree `d`, so the factor base is dense and cheap. Frobenius `x ↦ x²` and the
subfields `F_{2^d}` for `d | n` then allow a recursive descent — represent `F_{2^n}` as a
low-degree extension of `F_{2^η}` with `η ≈ √n`, and descend.

**For general `p` that descent vanishes**: `X^p − X = ∏_{a∈F_p}(X−a)` has `p` factors, so there
are no small subfields to descend through. That is the structural reason the quasi-polynomial
result does not transfer, and it is the same "structure enables the collapse" pattern as
everywhere else in this note.

**The measured crossover, which is honest about not finding one.** A pure-Python implementation
(one-sided FFS smooth-polynomial stage, not the full Joux–Lercier) verified 4,378 factor-base logs
and 48 targets across 24 runs, all against brute force or exact BSGS. Largest `n = 30`.

| bits | 16 | 20 | 24 | 28 | 30 |
|---|---|---|---|---|---|
| `F_{2^n}` (s) | 0.044 | 0.225 | 4.53 | 156 | 129 |
| `F_p` (s) | 0.008 | 0.020 | 1.33 | 66.6 | 96.4 |
| ratio | 5.7 | 11 | 3.4 | 2.35 | 1.34 |

**At equal bit size, `F_p` won at every measured `n`** — the asymptotic advantage is not visible
below 30 bits, and the agent said so rather than extrapolating. The advantage appears at
cryptographic size instead: a 795-bit prime-field DLP cost about 3,100–3,200 core-years (Boudot
et al. 2020), while a **30,750-bit** binary-field DLP cost about 2,900 core-years (Granger et al.
2021). Ratio: **38.7×**. I verified the arithmetic.

**So the security consequence runs the other way from my brief:** equal security needs a *much
larger* binary field. NIST's 128-bit security level is 3,072-bit RSA/DH; the naive continuation
puts 128-bit binary DLP near `1.2×10⁵` bits.

**And the conflation that causes the error.** Binary *elliptic curves* are different: `283`-bit
binary curves do give 128-bit security, because **ECDLP has no index calculus** — the generic
`√n` bound applies and the field representation buys nothing. Mixing up "binary-field DLP" with
"binary-curve ECDLP" is precisely how one arrives at the inverted conclusion, which is what
happened in my own brief.

**2020–2026 status.** Nothing extends quasi-polynomial DLP to large characteristic.
Kleinjung–Wesolowski (2022) and Lido (2026) prove it only for fixed characteristic or
characteristic logarithmic in the field order. Large `p` still uses TNFS at `L[1/3]`.

---

## Lattices: the dimension barrier, measured, and a correction to my brief

**Correction.** My brief said a general attack needs approximation `2^{o(d)}` and treated that as
the hard target. **That is not right**, and the agent caught it. `2^{o(d)}` is *achievable* in
randomized polynomial time — Schnorr's hierarchy gives `2^{O(d log log d / log d)}`. I checked
the exponent: `log log d / log d` is `0.33` at `d = 100` and `0.12` at `d = 10¹²`, tending to zero,
so `2^{d·loglog d/log d} = 2^{o(d)}`. **The barrier is quantitative, not absolute.**

**What is actually measured and what is actually hard:**

| bound | value |
|---|---|
| LLL (δ = 3/4) | `‖b₁‖ ≤ 2^{(d−1)/2} λ₁` |
| BKZ-β | `(6β²)^{d/(2β)} λ₁` at cost `2^{Θ(β)}` |
| best poly-time exponent known | `Θ(log log d / log d)` |
| NP-hard regime | factors `2^{(log d)^{1/2−ε}}` (Arora–Babai–Stern–Sweedyk; Khot) |

So there is a gap between what polynomial time achieves and where NP-hardness begins, and the
cryptographic question lives in that gap.

**The crossover, measured on knapsack lattices.** CJLOSS/Lagarias–Odlyzko lattices with planted
subsets, 20 trials per point, recoveries verified by exact subset-sum equality:

| planted gap `δ` | crossover dimension |
|---|---|
| 0.70 | `d* ≈ 27` |
| 0.50 | `d* ≈ 37–38` |

**Random `q`-ary lattices**: measured `log₂(‖b₁‖/det^{1/d})` of 0.67, 1.27, 1.79, 2.30, 3.07 at
`d = 20…60` against a proven bound of 4.75–14.75 — empirical root-Hermite factor ≈ `1.03`, rising
about `0.05` in log₂ per dimension. At `d = 100` LLL's output sits only ~`2⁵` above the
determinant scale, **and a planted vector much below that scale is invisible. That is the
measured wall.**

**Coppersmith is the structured exception, and this is the whole point.** For monic `f` of degree
`δ` mod `N` with root `|x₀| ≤ N^{1/δ−ε}`, the lattice has dimension `d = O(δ/ε)` and gap
`γ = N^{Ω(ε)}`. LLL's `2^{O(1/ε)}` is **independent of `N`**, so the *structure* supplies the gap
that the dimension alone cannot. No such dimension/gap pair is known for general factoring or DLP.

**Why general factoring and DLP lack it.** Factoring gives `pq = N` with `p, q ~ √N`: no unknown
is small, and no embedding places the secret a polynomial factor below the Gaussian heuristic. DLP
gives `g^x = h` with `x` uniform: one instance, no small root, no biased samples. **Lattice attacks
need a small root or many noisy samples; general instances give neither.** NFS's lattice steps are
auxiliary and constant-dimensional — its subexponential work is relation collection, not SVP.

**2024–2026.** No classical breakthrough. Ducas–Loyer (2025) prove a no-go for DSP-based
reduction. Gao et al. (2025/2026) sharpen deterministic balanced-semiprime factoring to
`O(N^{1/5} log^{13/5} N / (log log N)^{3/5})` via a rank-3 Coppersmith lattice — **still
exponential, far above NFS**. And SVP stays exponential: `2^{1.669n+o(n)}` classical.

## Quasi-polynomial DLP in small characteristic: implemented down to a working descent

The BGJT/Joux algorithm is the one place where a *sub-polynomial-in-`L(ε)`* algorithm exists for a
problem this note tracks, so it is worth separating what is proved from what is assumed.

**The algorithm.** Write `K = F_{p^n} = F_{q^k}[x]/(I)` with `q = p^η` and `k ≈ q`, where `I` is an
irreducible factor of `h₁(x^q)x − h₀(x^q)` with `deg h₀, h₁ ≤ 2`.  Then `x^q ≡ h₀(x)/h₁(x)` is a
low-degree Frobenius (Kummer case `x^q = cx`, or `μ^a x^b`).  The factor base is `h₁` together with
all linears `x + θ`, `θ ∈ F_{q^k}`.

From `∏_{ν∈F_q}(X − ν) = X^q − X` and a Möbius change `X ↦ (αX+β)/(γX+δ)`,

```
(γX+δ) ∏_{ν∈F_q} ((αX+β) − ν(γX+δ))  =  (αX+β)^q (γX+δ) − (αX+β)(γX+δ)^q .
```

With `X = x` and `x^q = h₀/h₁`, the left side is `q+1` linear factors and the right side has degree
`≤ 2`.  If the right side splits over `F_{q^k}`, logs mod `p^n − 1` give one sparse linear equation
in the factor-base logs; `~q` relations plus `log_g(g) = 1` determine the system.  Descent
substitutes `X ↦ h` for a target of degree `D`: the factors `h + τ` are the unknowns, each Möbius
matrix gives a sparse equation, and `log h` is written in terms of logs of lower-degree elements,
halving `D` per level.

**Small characteristic is essential.**  One needs `q = p^η` with `q ≈ n` and `x^q` of degree `≤ 2`,
i.e. `p^η ≡ O(1) mod n`.  Since `q ≥ p`, large `p` forces `q` large and the cost
`(max(q,k))^{O(log k)} = exp(O(log q log n))` blows up.  Mechanically, `x^p` has degree `~p`, so
the right side above has degree `~p` and splitting collapses to ordinary smoothness.  Fixing `p`
gives quasi-polynomial time; `p = L(α)` gives only `L(α + o(1))`.

**The complexity, honestly.**  BGJT (Barbulescu–Gaudry–Joux–Thomé, EUROCRYPT 2014; eprint
2013/400 — Kleinjung is in GKZ, not BGJT) prove heuristically `(max(q,k))^{O(log k)}` for `k ≤ q+δ`
*with a trap-free low-degree representation*.  For fixed `p = L(0)` this is
`exp(O((log log p^n)²))`, i.e. `n^{O(log n)}` in the bit size — below every `L(ε)`.  Assumed: such a
representation exists, the right-side splitting and smoothness heuristics, and full rank of the
linear system.  Joux (2013) had reached `L(1/4 + o(1))`.

**Implemented and re-run here.**  Exact arithmetic in `F_{2^{3m}} = F_{2^m}[x]/(x³ − μ)`, Joux
relations, CRT linear algebra mod `2^{3m} − 1`, degree-2 elimination.  I re-ran the two small cases
and got the agent's numbers:

| field | `q` | factor-base logs | targets vs brute force |
|---|---|---|---|
| `F_{2^12}` (4095) | 2 | 0/16 errors | 8/8 |
| `F_{2^18}` (262143) | 8 | 0 errors | 8/8 |

The agent additionally reports `F_{2^24}` (16.7M) with 0/256 factor-base errors and 2/2 targets
against an independent BSGS table, in 18 s.  Full rank required mixed Frobenius orbits plus
degree-1 Frobenius relations (a `p`-torsion deficiency otherwise); `F_{2^12}` needed `q = 2`, the
canonical `q = 4` being rank-deficient.

**The honest limit.**  `n = 3`.  The descent exercised is the decisive `2 → 1` step; the multi-level
`D → D/2` recursion — the source of the asymptotic gain — was not.  The next valid cubic-Kummer
field `F_{2^30}` needs `~10³` unknowns and `~10¹⁰` modular operations per prime.

**Since 2014.**  Rigorous: Kleinjung–Wesolowski (J. AMS 35 (2022) 581–624; eprint 2019/751) give
expected `(pn)^{2 log₂ n + O(1)}`, replacing the representation heuristic by elliptic models;
Lido (arXiv:2206.10327; Finite Fields Appl. 111 (2026) 102753) proves
`(log #K)^{O(log log #K)}` via elliptic presentations, for `p < n`.  GKZ (2014/2018) gave an
alternative.  Cheng–Wan–Zhuang, *"Traps to the BGJT algorithm"* (LMS J. Comput. Math. 17 (2014)
218–229) found non-Kummer heuristic failures and fixes.  **No large-characteristic extension**: the
quasi-polynomial regime remains `p = (log #K)^{O(1)}`; large and medium characteristic still
`L(1/3)` (NFS) or `L(α)`.

## Partial key exposure: what the lattice attacks consume

Four attacks were re-derived and run; all are conditional on leaked structure, and none is a
generic factoring algorithm.  That is the point worth recording.

**Coppersmith (1996/1997; Howgrave-Graham 1997).**  Let `f` be monic of degree `δ`, `N` an integer
with divisor `b ≥ N^β`, and `f(x₀) ≡ 0 mod b`.  If `|x₀| ≤ X = N^{β²/δ − ε}`, then `x₀` is found in
time `poly(log N, 2^{1/ε})` (heuristic).  Construction: shifts `x^j N^{m−i} f^i` (`0 ≤ i < m`,
`0 ≤ j < δ`) and `x^j f^m` (`0 ≤ j < t`), scale `x ↦ xX`, LLL; a short vector `h` satisfies
`|h(x₀)| < b^m`, hence `h(x₀) = 0` over `Z`.  For `b = p ~ N^{1/2}`, `δ = 1`, `X ~ N^{1/4}`.

*Re-run here:* `N` of 128 bits, `p = 17485029721327973713`, top 32 of its 64 bits known,
`X = 2^31 < N^{1/4} = 2^31.94`; `m = 14` (dimension 28) recovered `x₀ = 1390851409` and
`gcd(N, p_high + x₀) = p`.  (Top 34 bits already suffice at `m = 8`.)

**Boneh–Durfee (1999/2000; Herrmann–May 2010).**  If `d < N^δ` with `δ < 1 − 1/√2 = 0.2929`, then
`d` is recoverable (heuristic, `e ~ N`).  From `ed − kφ = 1` and `φ = N + 1 − (p+q)`,
`f(x,y) = 1 + x(A + y) mod e` with `A = (N+1)/2` has root `(2k, −(p+q)/2)`.  Shifts
`x^i f^k e^{m−k}` and `y^j f^k e^{m−k}`, LLL and resultants; Herrmann–May linearise `u = 1 + xy` to
shrink the lattice.

*Re-run here:* 128-bit `N`, `δ = 0.25`, `d = 1707665183`; `d` and both factors recovered exactly.
At `δ = 0.27` the toy lattices (`m ≤ 10`) did not reach the frontier — the `0.292` bound is
asymptotic, and the best 1024-bit record is `0.285` (Li–Zheng–Qi, DCC 2023).

**Heninger–Shacham (CRYPTO 2009).**  Theorem 1: given a `δ = 0.27` fraction of the bits of `p`,
`q`, `d`, `d mod (p−1)`, `d mod (q−1)`, with small `e`, branch-and-prune recovers the key in expected
`O(n²)` time with probability `1 − 1/n²`.  It grows candidates from the LSB: `p_i + q_i mod 2` is
determined by `N = pq`, so four bit-pair choices reduce to two, and known bits prune.  For `p, q`
alone, random bits need `α = β ~ 2 − √2 = 0.585` under the standard `γ ~ 1/2` branching heuristic
(Maitra–Sarkar–Sen Gupta 2010); the paper's rigorous polynomial case is `1/4` of the total bits with
complementary coverage.  So "30% of `p` and `q`" is below the asymptotic threshold; it still works
at toy size — the agent recovered both primes for 64-, 80- and 96-bit `N` (peak 2,704 / 31,232 /
1,311,680 states), and the tree exploded at 112 and 128 bits.

**The structural lesson.**  Each attack needs three things at once: a hidden integer confined to an
interval far smaller than its generic range; a polynomial congruence modulo a large divisor of `N`
or `e`; and a lattice bound turning the congruence into an equality over `Z`.  `N` alone leaves `p`
in `[1, √N]`, an interval of size `N^{1/2}`, and no writable polynomial has `p` as a small root —
the relation `x − p ≡ 0 mod p` requires `p` itself.  Boneh–Durfee needs `d` exceptionally short;
Heninger–Shacham needs leaked bits.  **These consume a non-generic information channel.**  Side
channels — cold-boot remanence (Halderman et al. 2009), timing (Kocher 1996), power and cache
leakage — supply exactly that channel; the countermeasure is to remove the leakage, not to change
the algebra.

**2020–2026.**  Suzuki–Takayasu–Kunihiro (TCS 2020) extend partial-key exposure to nearly full-size
`d`.  May–Nowakowski–Sarkar (EUROCRYPT 2022) factor CRT-RSA from `1/3` of `d_p, d_q` when
`e ~ N^{1/12}`; Zhou–van de Pol–Yu–Standaert (ASIACRYPT 2022) extend this to additive exponent
blinding.  Feng–Nitaj–Pan (IACR CiC 2024) use small `e` to save `log₂(e)` leaked MSBs of `d` over
Boneh–Durfee–Frankel.  The `0.292` barrier is unbroken.
