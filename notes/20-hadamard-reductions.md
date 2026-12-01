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

## The reduction table is complete — and one agent's shortcut is wrong

**Correction first, because it matters.** One agent reported that the round's premise was
out of date, claiming `4676` and the rest were "already closed by `H(4t) ⊗ H(7/11/13)`",
since `H(668)`, `H(716)`, `H(892)` are known. **That is wrong twice over**, and I tested it:

- `H(7)` cannot exist. Hadamard orders are `1`, `2`, or `≡ 0 (mod 4)`; 7 is none of these.
  So the Kronecker product is not merely unknown, it is undefined.
- Knowing `H(668)` does **not** give `T(167)`. The implication runs one way: a T-sequence of
  length 167 *would* construct `H(668)`. The converse fails, and `T(167)` is a strictly
  stronger object.

I also tested whether block inflation `M[(i,a),(j,b)] = H[i][j]·X_{i mod 4}[a][b]` could
rescue it, using `H(8)` and a verified `W(3)` to predict `H(24)`. Result: the diagonal of
`MMᵀ` is exactly 24 as required, but the off-diagonal blocks do not vanish — the
construction fails. The obstruction is that the failure-free version would need
`X_i X_iᵀ = w·I` for each block, i.e. each `X_i` a Hadamard matrix of order `w`, which for
`w = 7` is impossible.

So the round's premise stands: `4676` needs `T(167)`, and `T(167)` is not known.

**The complete table.** An agent extracted all 102 Williamson quadruples from the archive's
*data* (not its prose), verified every one, and redid the reduction for all 79 orders. The
result: **no archive `W(w)` greater than 13 divides any open `n/4`**, so the full table adds
nothing beyond the `w ≤ 34` analysis. The reduction is:

| `t` | closes | `w` |
|---|---|---|
| **167** | 4676, 8684 | 7, 13 |
| **179** | 7876, 9308 | 11, 13 |
| **191** | 6876 | 9 |
| **223** | 2676, 4460 | 3, 5 |
| **419** | 5028, 8380 | 3, 5 |
| **443** | 8860 | 5 |
| **479** | 5748 | 3 |
| **491** | 5892 | 3 |
| **571** | 6852 | 3 |
| **643** | 7716 | 3 |
| **719** | 2876, 5752 | 1, 2 |
| 283, 347, 359 | 7924, 9716, 7180 | 7, 7, 5 |

**Five objects each close two orders** — `T(167)`, `T(179)`, `T(223)`, `T(419)`, `T(719)`,
and none closes three. The remaining **61 orders have `n/4` prime** and admit no reduction
at all: no construction in this family reaches them, and each needs a direct object at
scale `m = n/4`.

## T(167), T(179), T(191), T(223) are all genuinely unknown

**And the folklore I was repeating is wrong.** I have been stating that T-sequences are
known "for all odd `n < 200` except 67 and primes above 71." Two agents independently flag
this as a garbled rendering. The actual record:

- Koukouvinos–Seberry (1991) settled `{odd t ≤ 59} ∪ {composite 63 ≤ s ≤ 199, s ≠ 183}` —
  excluding **all** primes from 63 to 199, not just those above 71.
- Đoković (2010, arXiv:1008.2043) then built further lengths, and the verified range is now
  **all `t ≤ 100` except possibly `t = 97`**.
- Beyond 100, only the listed families are established.

So `167, 179, 191, 223` are all primes above 100, outside every verified construction.
The T-sequence conjecture would imply them, but implication by an open conjecture is not
knowledge. Structured routes were checked individually and all fail: Golay needs
`g = 2^a10^b26^c` and 83, 89, 95, 111 are not; base sequences are known only to `n ≤ 43`
(need 83, 89, 95, 111); Turyn-type is known only for even `n ≤ 46` (need 56, 60, 64); and
the `6m+1` family of Xia–Xia–Seberry–Qin has explicit sequences only to `m ≤ 13`.

## The Paley near-miss is a dead end, and now provably so

Round three noted that the Paley set at 599 is off by exactly 4. An agent determined *why*,
and the answer closes the route.

**The defect of 4 is the row-sum deficit, not a separate phenomenon.** Parseval gives
`Σ_t |λ_i|² = p²`, so "`Σ|λ_i|² = 4p` at every non-trivial character" is *equivalent* to
`Σ r_i² = 4p`. The mean excess over the 598 characters is `(4p − Σr_i²)/(p−1)`, which is
`4` exactly when `Σr_i² = 4`. So the uniform 4 and the row-sum shortfall cannot be fixed
independently — fixing one fixes the other.

**Paley is a strict local optimum.** For a pair flip `{j, −j}` the exact defect change is

    Σ_{t≠0} Δ_t² = 32p(p−1) = 11,462,464,

**independent of `j`**. So every one of the 299 possible pair flips raises the defect by the
same amount; there is no improving single move. The `a₀` flip is an exact flat direction.

Consequently simulated annealing from Paley cannot descend: it returns `D` unchanged, while
annealing from random bottoms out at `D ≈ 2.2–2.5×10⁷` — still 4× worse than Paley's
`5.73×10⁶`. **Paley is the best point in the basin, and it is not on a path to a solution.**

One further sharpening: the Paley sequence is **antisymmetric** (`a_{−j} = −a_j`), not
symmetric, so it is not even the right shape for a Williamson row — symmetrising it destroys
the property entirely (`|λ|²` spreads over 0.02–3247). The near-miss was an artefact of
comparing the right number in the wrong symmetry class. I verified the antisymmetry directly
(`a₁ = 1`, `a₅₉₈ = −1`).

## The reduction landscape is fully mapped — and small Williamson orders cannot help

An agent extracted and verified **all 102** Williamson quadruples from the archive's data:
every one is symmetric `±1` circulant with `A²+B²+C²+D² = 4wI`, zero failures. The set is
1–33 odd, then 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79, … up to 811, with
35, 47, 53, 59 proved nonexistent.

**The decisive structural fact: no missing odd `w < 167` divides any open `n/4`.** The
reason is visible by factoring all 79:

> Every open `n/4` is either prime, or is one large prime times a factor drawn only from
> `{2, 3, 5, 7, 9, 11, 13}` — and Williamson matrices are already known at all of those.

So **there is nothing between `w = 13` and the large prime cofactors**. Finding `W(37)`,
`W(65)`, `W(101)` or any other small missing Williamson order would close **zero** open
Hadamard orders. Small-order Williamson research, however satisfying, is irrelevant to this
frontier.

**Leverage is capped at two orders.** Exactly four `w` close two orders each:

| `w` | closes |
|---|---|
| **167** | 4676, 8684 |
| **179** | 7876, 9308 |
| **223** | 2676, 4460 |
| **419** | 5028, 8380 |

88 further odd `w` would close one order each. No `w < 2500` closes three or more.

**Reduced order count, resolving a discrepancy between two agents:** 17 orders reduce using
the archive's `W` set, and 62 do not. The second agent's "18 reducible" counted `5752`
against the trivially-valid but unarchived `W(2)`; both are correct under their own
convention. The 61 with `n/4` prime plus `5752` are the irreducible core.

**And the deepest target is now unambiguous.** `W(167)` is simultaneously the
highest-leverage missing object (closes two orders), the smallest residual target, and the
only classical object whose loss the archive does not work around — order 668 was built by
Goethals–Seidel `G(B(166,1))`, *not* by a Williamson matrix of order 167. The search at 167
was run and calibrated honestly: tabu solves `n ≤ 21`, fails 25 and above; the exact
frontier from round three is 37. Against that, 167 is 4.5× beyond reach, and the observed
energies (~9.3×10³–1.1×10⁴ against a required 0) are uninformative, as the agent said.
