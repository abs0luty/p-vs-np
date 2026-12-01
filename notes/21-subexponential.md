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

*(Further sections appended as the round's agents report.)*
