# 20 — Hadamard round four: reductions and smaller targets

Round three (note 19) established that the classical toolkit is exhausted at the 79 open
orders and that the object for order 2396 is pinned exactly. Round four starts from a
different question: **can an open order be reduced to a smaller object that is actually
tractable?**

That turns out to be yes, for some orders, and it changes the target list.

## First: every claim in note 19 re-verified independently

Before building on round three, an agent re-derived all five central claims with fresh code
(no repository script imported). All five pass.

| # | claim | result |
|---|---|---|
| 1 | Legendre-symbol pair at ℓ=599 gives `H(1200)` | **PASS** |
| 2 | Williamson quadruples at v = 7, 13, 21, 25, 27, 33, 37 | **PASS** (all seven) |
| 3 | profile counts 28 / 34 / 39 / 43 | **PASS** |
| 4 | Paley near-miss at 599, `\|λ(χ)\|² = 600` | **PASS** |
| 5 | seven factorisations of open orders | **PASS** |

**The Paley near-miss now has a derivation, not just a measurement.** Let `D` be the
non-zero quadratic residues mod 599. Then `|D| = 299` and `|D ∩ (D+d)| = 149` for every
`d ≠ 0` — checked exactly. For `s = +1` on `D` and `−1` elsewhere, `P(0) = 599` and
`P(d) = −1` for all `d ≠ 0`. Since `Σ_{j} ω^{tj} = 0` for `t ≢ 0`, one gets
`Σ_{d≠0} ω^{td} = −1`, hence

    |λ(ω^t)|² = 599 − Σ_{d≠0} ω^{td} = 599 + 1 = 600

for every one of the 598 non-trivial characters. Four rows therefore give `2400` against
the required `2396` — excess exactly `4`. The numeric DFT agrees to `1.6×10⁻¹²`.

**Two independent confirmations worth noting.** The `v = 7` Williamson count was obtained
twice by different routes: 60 ordered admissible quadruples with `a₀ = +1`, times `2⁴` sign
choices, giving 960 — matching note 19's figure. And the profile counts were recomputed by
two different enumeration strategies at every order.

**One qualification, stated by the agent itself:** claim 1's bordered array is a standard
2-circulant construction it derived and built independently, so the *substantive* content
(the pair identity and that it yields a Hadamard matrix) is verified exactly, but the array
convention is its own rather than the repository's. Claim 2 verifies existence by parsing
existing solution files rather than by fresh search — permitted, and it checked all seven
orders rather than the three requested.

Nothing in round three was found to be wrong. That matters, because round four's reductions
are built entirely on top of it.

---

*(Further sections appended as the round's agents report.)*
