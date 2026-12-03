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

## Correction: the target is a T-*matrix*, not a T-*sequence* — and that is easier

This is the most consequential correction of the round, because it changes what is being
searched for.

**Cooper–Wallis consumes T-matrices of order `t`**, not T-sequences. The two differ:

| object | condition |
|---|---|
| T-**sequence** | **aperiodic** autocorrelation sums to zero: `N_A(j)+N_B(j)+N_C(j)+N_D(j)=0` for `j = 1..t−1` |
| T-**matrix** | **periodic** autocorrelation sums to zero off-peak: `Σ_i P_i(s) = 0` for `s ≠ 0` |

Every T-sequence gives a T-matrix, but not conversely — the literature says this explicitly
("T-sequences generate T-matrices but not conversely"). **So the round's targets are easier
than they were stated.** Earlier searches in this project minimised the *aperiodic* energy,
which is the wrong objective: they were solving a strictly harder problem than the one that
closes the Hadamard orders.

**What that implies for the reduction table.** Where this note says "T(167)" it should be
read as "a T-matrix of order 167". A T-matrix may exist at 167 even though no T-sequence
does, and that would suffice for `H(4676)` and `H(8684)`.

**The `6m+1` family applies to exactly one of 283/347/359.** Xia–Xia–Seberry–Qin requires
`t ≡ 1 (mod 6)` and `t = a² + 3b²`. I verified: `283 = 16² + 3·3²` with `283 ≡ 1 (mod 6)`,
so `m = 47` is viable. But `347` and `359` are both `≡ 2 (mod 3)`, and a prime is a sum
`a²+3b²` only when it is 3 or `≡ 1 (mod 3)` — so **the structured construction provably
cannot reach them**. That is an exclusion, not a failed search.

**Validation and search.** The pipeline was validated end to end: `T(17) + W(7) → H(476)` and
`T(19) + W(7) → H(532)`, both with all blocks verified. The `6m+1` implementation reproduces
the known cases `t = 13` and `t = 19` exactly. Search results:

| `t` | generic best `E` | `E/(t−1)` | `6m+1` structured |
|---|---|---|---|
| 283 | 4998 | 17.7 | **1248** (mean defect ≈ 4.4) |
| 347 | 6860 | 19.8 | excluded (not `a²+3b²`) |
| 359 | 8684 | 24.3 | excluded |

**And the calibration caveat is stated properly**: the generic search fails even on the *known*
T-matrix orders 101 and 197 (best `E` 400–2300), so a nonzero `E` here is a search
limitation, not evidence of nonexistence. (It also fails at 127, but 127 is *open*, not known —
see the correction at the end of this note.) No T-set was found; no `H(7924)`, `H(9716)` or
`H(7180)` was built. Only the calibration matrices are claimed.

**Why this matters going forward.** Every "T(t)" target in this note is a T-matrix target,
and the correct objective is the periodic one. Any further search should be run against
`Σ_{s≠0}(Σ_i P_i(s))²`, not the aperiodic energy.

## Counting profiles: two levels, and a number of mine corrected

For T-matrices the row sums are **not** forced odd, because `{0,±1}` entries mean a row sum
can have any parity. That splits the profile count into two levels, and I had conflated them.

| level | condition | `t = 223` | `t = 669` |
|---|---|---|---|
| ternary (`{0,±1}` rows) | `Σ r_i² = t` | **9** | **23** |
| `±1` rows | `Σ r_i² = 4t` | 18 | 43 |

I verified all four counts by enumeration. **My earlier statement of "23 solutions" for
`t = 223` was wrong** — 23 is the ternary count at `t = 669`, not at 223. The correct figure
at 223 is 9, which an agent caught and I confirmed. Note 19's "43" is the `±1`-level count
for order 2676, which is right.

The nine ternary profiles at `t = 223` are `(1,1,5,14)`, `(1,1,10,11)`, `(1,2,7,13)`,
`(2,5,5,13)`, `(2,7,7,11)`, `(3,3,3,14)`, `(3,3,6,13)`, `(5,6,9,9)`, `(5,7,7,10)`.

## Cooper–Wallis composition: the transform-first variant fails

An agent verified the composition order matters. The correct form is

    Y_i = Σ_j T_j ⊗ W_{ij},  then the Goethals–Seidel array on the Y_i,

giving `H(4tw)`. A "transform-first" variant — applying the Hadamard transform to the T-set
before tensoring — produces a matrix that **fails** `HHᵀ = n·I`. This was checked
numerically, so it is a convention fact, not an opinion.

Verified exactly at the target shape: `T(37)·W(3) → H(444)`, `T(47)·W(3) → H(564)`,
`T(107)·W(3) → H(1284)`, `T(209)·W(3) → H(2508)`, `T(107)·W(5) → H(2140)`, and
`GS(T(t)) → H(4t)` for **83 of 83** archive T-sets with `t ≤ 300`. The pipeline is sound.

**`T(223)` and the `6m+1` family.** The Xia–Xia–Seberry–Qin construction is now implemented
and verified on **every prime case the paper tabulates**: `t = 7, 13, 19, 31, 37, 43, 61, 67,
73, 79`, all satisfying `ΣQ_iQ_i⁻¹ = t` and giving exact `H(4t)`. That **beats the round-three
attempt**, which failed at `m = 13` — so that failure was an implementation gap, not a
construction limit, and the round-three note should not be read as evidence about the family.

At `m = 37` (`t = 223`, with `223 = 14²+3·3²`), the count conditions are integral
(`r = 35`, `|Y| = 39`, `λ = 15`, `μ = 21`) and **no arithmetic obstruction exists**. But the
paper's explicit tables stop at `m ≤ 13` and the prime-power case is stated as a
**conjecture**, so `m = 37` is neither reachable nor refutable from the published work — and
a proof of impossibility would refute the paper's own conjecture.

## The Legendre array needs a normalised pair — a convention subtlety, proved in Lean

Formalising the Legendre route surfaced something the informal treatments gloss over. The
Fletcher–Gysin–Seberry bordered array is Hadamard **only for a normalised pair**
`Σa = Σb = 1`.

The check: row 0 against the first core block gives `−2 + Σa + Σb`. I computed it —

| `Σa` | `Σb` | value |
|---|---|---|
| +1 | +1 | **0** ✓ |
| +1 | −1 | −2 |
| −1 | +1 | −2 |
| −1 | −1 | −4 |

— so only the `(+1, +1)` case gives orthogonality. But the Legendre hypothesis only forces
`Σa, Σb = ±1`, not `= +1`. The fix is to build the array from `(Σa)·a` and `(Σb)·b`: a
global sign is invisible to the autocorrelation `P_x` and to the `±1` condition, and
corresponds to negating rows and columns of `H`, which preserves Hadamardness.

This is the precise sense in which a naive implementation "fails to verify" — not a bug, but
an unstated normalisation. The formalisation proves `row_zero_orthogonal` under the
normalised hypothesis, along with the entry condition, the sum identity
`Σ_s P_x(s) = (Σ_j x_j)²`, and `Σa, Σb = ±1`. The full `AAᵀ = (2ℓ+2)·I` for every row is not
yet proved; the remaining gap is case assembly across the block types, not a missing lemma.

## T(167): the pipeline is solid, the search is not the right one

**Pipeline validated end to end**, exactly as SageMath implements it:
`e₁ = GS(X₁,X₂,X₃,X₄)`, `e₂ = GS(X₂,−X₁,X₄,−X₃)`, and so on, with `H = Σ eᵢ ⊗ Wᵢ`. Verified
in exact integers with entries `±1` and `HHᵀ = n·I` at: `T(3)→H(12)`, `T(6)→H(24)`,
`T(3)×W(7)→H(84)`, `T(3)×W(13)→H(156)`, `T(6)×W(7)→H(168)`, `T(6)×W(13)→H(312)`. So the
construction chain is sound, including the `w > 1` cases.

**Necessary conditions at `t = 167`.** The trivial character gives `s_A²+s_B²+s_C²+s_D² = 167`
with `sᵢ ≡ nᵢ (mod 2)`. Exactly **five** multisets survive — I verified:

| multiset | `Σ s²` |
|---|---|
| (1, 2, 9, 9) | 167 |
| (1, 3, 6, 11) | 167 |
| (1, 6, 7, 9) | 167 |
| (3, 3, 7, 10) | 167 |
| (5, 5, 6, 9) | 167 |

The largest has `Σ|sᵢ| = 25 ≤ 167`, so none is excluded by the partition. No obstruction.

**Calibration ceiling: `t = 21`**, established by two independent methods (annealing and an
exact SAT model), both producing verified T-sets at `t = 6, 13, 21`. Against a required
`t = 167` that is **8× short**, so the failure is a coverage statement and the agent said so.

**But the objective was the aperiodic one.** This search minimised
`E = Σ_{s≠0}(Σᵢ Nᵢ(s))²`, which is the **T-sequence** condition, not the T-matrix one. So it
was solving the strictly harder problem — the same trap the round's earlier searches fell
into. At `t = 167` it reached `E = 244` against a random baseline of about `t²/8 ≈ 3500`: a
strong descent, still hundreds from zero, and not measuring the object that actually closes
the orders.

**Nobody has yet searched `T(167)` with the periodic objective.** That is the concrete next
step this round produced, and it is cheap to state: re-run the same annealer and SAT model
against `Σ_{s≠0}(Σᵢ Pᵢ(s))²` rather than the aperiodic energy.

**Context worth keeping straight.** Order 668 was resolved in August 2026 by a *bordered*
Goethals–Seidel array over `Z₁₆₆` — four `±1` sequences of length 166 plus a width-4 border —
not by a T-sequence of length 167. That is the same shape as the Legendre-quadruple route in
note 19, and it is why `T(167)` remains genuinely open rather than a lookup.

## Two constructions, two different requirements — and I resolved the contradiction by testing

Two agents disagreed about whether a periodic-only T-set closes `H(4tw)`. Both turned out to
be right, about different constructions. This needed a direct experiment, and I ran it.

**The archive's `G(T,W)` is Turyn's sequence product, and it needs the aperiodic condition.**
An agent reverse-engineered it from the PNGs rather than guessing: `U_j[bt+a] = Σᵢ M[j,i]·xᵢ[a]·W_{i⊕j}[b]`
with `M = [[1,1,1,1],[−1,1,−1,1],[1,−1,−1,1],[−1,−1,1,1]]` and the Williamson index **XORed**
with the row index, followed by the Goethals–Seidel array. It reproduced nine archive orders
**byte-for-byte** (`t=59,w=7 → 1652`; `t=13,w=51 → 2652`; `t=5,w=121 → 2420`; and six more),
which is strong evidence the reverse-engineering is correct. The XOR pairing is essential: the
no-XOR variant is not a Hadamard at all.

**The textbook Cooper–Wallis form needs only the periodic condition.** `H = Σᵢ eᵢ ⊗ Wᵢ` with
the `eᵢ` the four GS-variants of the T-matrices. This is a *different matrix* from the
archive's, but it is a valid Hadamard of order `4tw`.

**I tested this on the disputed object.** `hadamard_search/m6_t37.txt` is periodic-only —
I confirmed `pac(s) = 0` for all `s ≠ 0` but `nac(1) = nac(2) = 1` — with one non-zero per
column. Results:

| construction | order | verdict |
|---|---|---|
| `GS` direct on the T-matrices (`w = 1`) | 148 | **valid**, `HHᵀ = 148·I` |
| textbook `Σ eᵢ ⊗ Wᵢ` with `W(7)` | 1036 = 4·37·7 | **valid**, `HHᵀ = 1036·I` |

So a periodic-only T-set **does** close the `w > 1` order, provided the textbook form is used.
The pipeline agent's warning is real but narrower than it sounded: it applies to the
archive's Turyn product specifically, not to Cooper–Wallis in general.

**Consequence: the round's plan is sound.** The target really is a T-*matrix* of order 167, and
the periodic objective is the right one. Any T-set found that way closes `H(4676)` and
`H(8684)` via `Σ eᵢ ⊗ Wᵢ`. A verifier now exists that enforces the right conditions and
raises rather than returning an unverified matrix — which is exactly the guard this round
needed, given how easily the two conventions get confused.

## T(191): a strict local minimum, and the shared structure of 167/179/191

**Pipeline validated through `w > 1`**: `T(t) + W(9)` verified as `HHᵀ = 36t·I` for
`t = 1, 9, 21, 47, 65, 93` (orders 36 to 3348), plus block-Gram checks at `T(189) → H(6804)`
and `T(195) → H(7020)`. Only `T(191)` is missing for `H(6876)`.

**The conditions, in Laurent-polynomial form.** The definition is equivalent to
`Σ Aᵢ(x)Aᵢ(x⁻¹) = t`, which yields: `Σ sᵢ² = t` at `x = 1`; `Σ uᵢ² = t` at `x = −1` where
`uᵢ = Σ aᵢ(j)(−1)^j`; every distance-`d` same-colour pair count even; and
`tᵢ ≡ sᵢ ≡ uᵢ (mod 2)`. The four-square representation counts I verified are

| `t` | 167 | 179 | 191 | 223 |
|---|---|---|---|---|
| representations | 5 | 6 | 5 | 9 |

all compatible with a valid weight vector and with pair-parity. **No arithmetic obstruction
at any of them** — for the fourth round running, the conditions are satisfiable and the
difficulty is constructive.

**The search hits a strict local minimum.** Warm starts from the nearest known lengths are
excellent but rigid: `T(189)` plus two insertions gives `E = 81`; `T(195)` truncated gives
178; deleting four consecutive positions gives 162. All are strict single-move minima — all
`8·191` moves increase `E`. An **exhaustive** re-optimisation over all `8⁸ = 16,777,216`
assignments in three separate 8-position windows found nothing lower, and 18 annealing
configurations never beat 81. So the barrier is not effort but basin structure.

**A correction on the Turyn route.** `Turyn(48) ⇒ T(191)` requires more than vanishing
NPAC: the odd part of the construction forces `c_m + c_{−m−1} = 0` for `C(z) = Y(z)X(z⁻¹)`,
a cross-correlation antisymmetry. Sum-NPAC alone is **not** sufficient — the agent found that
Sage's `l = 13` passes while an NPAC-only `l = 13` output fails. So any Turyn search must
enforce the antisymmetry, and a search that doesn't is invalid regardless of its energy.

**The three lengths are one structural class.** `167, 179, 191` are all primes `≡ 3 (mod 4)`,
and as `4l − 1` they need Turyn `l = 42, 45, 48` — an arithmetic progression sitting at the
tail of the archive's missing `4l−1` list `{26, 32, 35, 38, 41, 42, 45, 47, 48}`. Every
constructive family misses them by the same margin: Golay `2g+1` fails (`g = 83, 89, 95` are
not Golay lengths), base sequences need `n > 43`, Turyn-type needs `n > 46`, and Yang
multiplication cannot help a prime. They are just beyond every known factory, uniformly.

That gives the round a clean statement of where the frontier actually is: **not one hard
order but a band of primes `≡ 3 (mod 4)` sitting immediately past the last constructive
family** — and progress on any one of them most likely means a new Turyn, TT or base-sequence
instance, not a stronger local solver.

## T(179): the strongest search of the round, and a clean parity structure

**Calibration ceiling `t = 47` — the highest any agent reached.** The TT annealer found
`TT(16)` (known to exist) and Turyn's map produced a valid `T(47)` **without consulting the
archive**, with `H(188)` verified. A PB-CNF SAT model solved `TT(8)` instantly and `TT(16)` in
about 30 s. Both fail `TT(24)`. Against the other agents' ceiling of 21, this method is more
than twice as far, and it is the one I would push further.

**Six absolute profiles** for `t = 179`, which I verified: `(13,3,1,0)`, `(12,5,3,1)`,
`(11,7,3,0)`, `(9,9,4,1)`, `(9,8,5,3)`, `(9,7,7,0)`. All admit feasible counts, and parity
forces three odd `aᵢ` with the even one `≡ 0 (mod 4)`.

**A neat parity invariant.** Reducing the definition mod 2 gives `m_s = #{j : colour(j) = colour(j+s)}`
must be **even** for every `s ≠ 0`. The Paley partition `{0}, QR, NQR` satisfies this with
`m_s = 88` for **every** shift — I verified the constant. The agent derived it from the
`F₄` equation `Σ α_c α_c^{2⁸⁹} = 1`, noting `ord₁₇₉(2) = 178` so all non-trivial characters
are Galois conjugate and no rational obstruction can arise.

**Pipeline verified at the exact target shape:** `G(T(37),W(3)) = 444`, `G(T(47),W(11)) = 2068`,
`G(T(177),W(11)) = 7788`, `G(T(177),W(13)) = 9204` — the last two using the identical code
path needed for `H(7876)` and `H(9308)`. All exact.

**Search, and it is inconclusive rather than negative.** With the Paley colouring fixed,
14 annealers over ~7.5×10⁸ moves reached `ΣN(s)² = 1328`; a 720,545-clause SAT encoding
(validated by recovering a valid `T(47)`) ran 240 CPU-seconds each on four solvers without
deciding. Over all colourings, best energy 288. No `T(179)`, no `H(7876)`, no `H(9308)` —
and no nonexistence claim.

**The equivalent object is `TT(60)`** — lengths `60,60,60,59`, with `N_A+N_B+2N_C+2N_D = 0` —
whose sum identity `a²+b²+2c²+2d² = 358` has 16 mod-8-consistent profiles. That is a second,
structurally different target for the same order, and it is the one the `t = 47` calibration
already reaches furthest toward.

## The 599 attack, and a correction to round three's baseline

**The round-three "best defect 157,216" was not a valid state.** Its row sums are
`(−31,−7,−23,−31)`, giving `Σr_i² = 2500`, but the `k = 0` Fourier condition of the block
identity is exactly `Σr_i² = 4·599 = 2396`. I verified: `961 + 49 + 529 + 961 = 2500 ≠ 2396`.
So that state could never have become a solution, and all of round three's "closest approach"
framing inherited the error. The best *feasible* prior state was 158,336.

**The new best is 148,800 and it is feasible.** Row sums `(17,17,27,33)` give
`289 + 289 + 729 + 1089 = 2396` exactly. That is **6.02% below the true feasible prior** and
5.35% below the (invalid) 157,216 figure. Independently confirmed by a second verifier.

**What produced the gain.** Weight-preserving moves that swap across *two* sequences
simultaneously (prior work moved one), plus iterated-local-search kicks and parallel tempering
over 14 replicas with geometric temperatures. All 28 profiles were searched by a
hill-climbing portfolio, then PT intensified the best. Trajectory: 153,664 → 149,760 →
148,800. A second profile `(9,11,13,45)` reached 158,016, and 7-replica variants were worse,
so the improvement comes from the tempering and the two-sequence moves, not the starting point.

**Multiplier invariance is a Turyn artefact, not a generic property.** The `v = 37` solution is
invariant under `{±1, ±6}` because `2·37 − 1 = 73` is prime, but the agent's own `v = 33`
solution and every archived solution at `v = 11,13,19,23,29,31` have only `±1`. So
invariant-subspace search cannot be calibrated at the generic `v = 33`, and it targets exactly
the degenerate family that `1197 = 3²·7·19` does *not* provide at 599.

**Calibration is split, and stated clearly.** The exact meet-in-the-middle solves `v = 33`
(3.5 s) and `v = 37` (175 s, with the 148×148 matrix verified); `v = 39` exceeds the 36 GB
cap. But the *parallel-tempering heuristic itself* does not solve 33 or 37 (best `D` 128 and
192). So only the exact component is calibrated at 33/37, and the 599 defect should be read as
an extrapolation of the heuristic, not a calibrated measurement. The agent said so rather than
blurring it.

**Paley cannot seed a symmetric search at all.** The Legendre sequence at 599 is skew,
`χ(−t) = −χ(t)`, so no odd-length `±1` *symmetric* circulant row equals it. Its symmetric
relatives `χ(t² − c²)` carry the right mean (`|λ(k)|² = 600`) but have 4-fold defects of
1.3–5.9×10⁶ — 9 to 40× worse than a local minimum. Paley was a diagnostic, not an initialiser,
which is consistent with the round-three finding that it is a strict local optimum.

---

# Round-up

Twenty agents, twenty reports. **No matrix, no closed order.** But this round changed what the
target *is*, which is more useful than another failed search.

**1. The target moved from one order to a band.** `2396` is not special. The real frontier is
a set of primes `≡ 3 (mod 4)` sitting immediately past the last constructive family —
`167, 179, 191, 223, …` — each of which needs a Turyn, TT or base-sequence instance one step
beyond what is known.

**2. Reductions are fully mapped and small-order work cannot help.** Verified across all 79
open orders: every `n/4` is a prime, or one large prime times a factor from
`{2,3,5,7,9,11,13}` — and Williamson matrices are known at all of those. So no missing
`W(w) < 167` closes anything. Leverage caps at **two orders**, attained by exactly four
objects: `T(167)`, `T(179)`, `T(223)`, `T(419)`.

**3. One real numerical improvement.** The 599 defect is now 148,800, feasible, 6.02% better
than the true prior — and the old 157,216 baseline turned out to be weight-infeasible.

**4. Three Lean modules added**, all audited, build at 26 jobs with zero `sorryAx`:
`Williamson` (the array is Hadamard from symmetry + commutativity + the four-matrix identity,
with `IsUnit` shown necessary by counterexample), `CooperWallis` (the reversal permutation's
properties and the order-`4t` theorem), and `Legendre` (the sum identity and one full block row,
with the normalisation condition proved necessary).

**5. A resolved contradiction that mattered.** Two agents disagreed on whether a periodic-only
T-set closes `H(4tw)`. Both were right about different constructions, and I settled it by
experiment rather than argument.

### Corrections this round

| I or an agent asserted | Actually |
|---|---|
| 23 row-sum profiles at `t = 223` | 9 (ternary) or 18 (`±1` level); 23 is the count at `t = 669` |
| `4676` already closed by `H(668) ⊗ H(7)` | `H(7)` cannot exist; `H(668)` does not give `T(167)` |
| round three's best 599 defect was 157,216 | that state is weight-infeasible (`Σr² = 2500`); true prior was 158,336 |
| T-sequences known for odd `n < 200` except 67 and primes > 71 | garbled; the verified range is `t ≤ 100` except possibly 97 |
| the `6m+1` family fails at `m = 13` | it succeeds there; round three's failure was an implementation gap |

The last one matters beyond bookkeeping: round three used that failure as evidence about the
family's reach. It wasn't.

### Where this actually stands

The 79 open orders are not a wall to be brute-forced. They are a **uniform boundary** — every
one sits just past a constructive family that has run out. The single most promising next step
is not more compute at 599 but the `T(179)` method at `TT(60)`, since that calibrates to `t = 47`
and `TT` is exactly the structure it solves. Second is re-running the `T(167)` search against
the periodic objective, which no one has yet done.

Neither is likely to succeed on one machine. Both are cheap to try, correctly posed, and
calibrated — which is what this round was for.

## Round six: T(167) closed on the QR-invariant family, and a correction

**The target.** A T-matrix of order 167 — the *periodic* object Cooper–Wallis consumes — closes
`H(4676)` and `H(8684)` via the multiplications `4·167·7` and `4·167·13`. Per the reduction table
this was the highest-leverage open case, and it had not previously been searched with the periodic
objective.

Four sequences `a_i ∈ {0, ±1}^167` with exactly one nonzero per position. With periodic
autocorrelation `P_i(j) = Σ_k a_i(k) a_i(k+j mod 167)` and `R_j = Σ_i P_i(j)`, a T-matrix is
`R_j = 0` for every `j ≠ 0` (`R_0 = 167` is automatic). The defect is `E = Σ_{j=1}^{166} R_j²`, so
`E = 0` iff T-matrix. The trivial character forces `Σ_i (Σ_k a_i(k))² = 167`, giving five
admissible profiles.

**Complete exclusion on the large-multiplier family.** Let `G` be the quadratic-residue multiplier
group mod 167 (`|G| = 83`, generated by 2). It has exactly three orbits on `Z/167`: `{0}`, `QR`,
`NQR`, and `QR` is a `(167, 83, 41)` difference set: `|QR ∩ (QR − j)| = |NQR ∩ (NQR − j)| = 41` for
every `j ≠ 0` (verified). A `G`-invariant state is constant on each orbit, so the invariant family is
**exactly** the `8³ = 512` assignments of `(colour, sign) ∈ {0..3} × {±1}` to the three orbits.
Because `|G| = 83` is prime, invariance up to sequence permutation or sign flip reduces to strict
invariance (there is no nontrivial homomorphism `Z_83 → S_4` or `→ {±1}⁴`), so this is the full
large-multiplier family, including the order-166-invariant subcase.

All 512 were enumerated exactly (I re-ran the verifier):

| quantity | value |
|---|---|
| candidates | 512, all fixed by the multiplier and constant on orbits |
| solutions `E = 0` | **0** |
| minimum `E` | **166**, attained by 64 assignments |
| structure of every minimiser | `R_j ≡ −1` at all nonzero shifts |
| Legendre sequence | `P(0) = 167`, `P(j) = −1` for `j ≠ 0`, so `E = 166` |
| next energies | ≈ `1.09 × 10⁶`, ≈ `1.12 × 10⁶`, … |

So no `G`-invariant T(167) exists, and the optimum is the constant-defect Legendre sequence — the
`t = 167` analogue of the 599 Paley near-miss: a difference-set object with constant off-peak
autocorrelation where zero is required. **It does not rule out** a non-`G`-invariant T(167), nor the
order-2 `(−1)`-invariant or generic families.

**The local-search null is uninformative.** Fourteen processes, `≈ 8.5 × 10⁸` state evaluations,
best `E = 224`; but the identical solvers cannot recover *known* T-matrices (`t = 31` stalls at
`E = 2`, `t = 101` at `E = 84`, and so on). The null rules out only "found by this heuristic".

**Pipeline calibration.** All 91 archive T-sequences were checked to be periodic T-matrices (exactly
one nonzero per position, `R_j = 0`), lengths up to 2081, plus the five stored T-matrices. The
implication used is exact: `PAF_i(j) = NPAF_i(j) + NPAF_i(t−j)`, so aperiodic-zero implies
periodic-zero. T-matrices are therefore known far above 167; the barrier at 167 is order-specific,
not size.

**Correction.** An earlier section of this note said the search fails on "known T-matrix orders 101,
127 and 197". The primary source (arXiv:2610.27175v2) states T-matrices are known for **all
`t ≤ 126`**, plus **151, 163, 181, 197**, and that the **smallest open case is `t = 127`**. The
failure at 127 was therefore not a calibration failure; only 101 and 197 were known-case failures.

**And the periodic objective does not unlock reach.** It is the right object to search, but the same
solvers still stall on `t = 31`, where a T-matrix exists. The objective was never the bottleneck.

## Round fourteen: T(127), and an exact exclusion of every large-multiplier invariant

Target: a periodic T-matrix of order 127, the smallest open case. No candidate was found, and the
null has exact content.

**QR family, exact.** 127 is prime; the QR subgroup has order 63 with orbits `{0}`, `QR`, `NQR`. All
`8³ = 512` invariant assignments were enumerated: **minimum `E = 126`, zero T-matrices**. The 64
minimisers have `R_j = −1` at every `j ≠ 0` (the Legendre/Paley states). `QR` is a `(127, 63, 31)`
difference set, and the natural object has `|λ(χ)|² = 128 = 127 + 1` at all 126 nontrivial characters —
the 127 analogue of the 599 near-miss. The minimisers are weight-infeasible: row sum 1, so
`Σ rᵢ² = 1 ≠ 127`.

**A stronger exact exclusion.** For an `H`-invariant state with `|H| = d`, the orbits have size 1 and
`d`, so each row sum is `rᵢ = eᵢ + d·zᵢ` with `eᵢ ∈ {−1,0,1}`. The necessary condition `Σ rᵢ² = 127` is
**unsatisfiable for every divisor `d ≥ 6` of 126**, i.e. `d ∈ {6,7,9,14,18,21,42,63,126}` (exhaustive
square-sum check). Hence:

> No T-matrix of order 127 is invariant under any multiplier subgroup of order `d ≥ 6`. Any T(127)
> must have multiplier invariance of order at most 3.

This covers the QR group (`d = 63`). Caveat: strict invariance; invariance up to a multiplier
character or a sequence permutation is not covered. Exhaustive enumerations confirm the minima for
`d = 126, 63, 42, 21, 18, 14`.

**Local search, calibrated.** Thirteen runs of 420 s (6.72×10⁹ state evaluations) reached best
`E = 112` at 127. The same solver recovers `T(13)`, `T(21)`, `T(31)` and `T(33)`, but fails known cases
from `t = 35` upward, so its ceiling is about `t = 33` and the 127 null is uninformative about
existence.

**Structured routes.** Golay needs `t ≡ 1 (mod 4)`; 127 is 3 mod 4, blocked. Turyn needs `Turyn(32)`,
unavailable. The `6m+1` arithmetic applies (`127 = 6·21+1 = 10² + 3·3²`), but published explicit
sequences stop at `m ≤ 13`. Legendre pairs and quadruples construct `H`, not T-matrices. Base
sequences leave `n ∈ [43, 63]`, outside the established range.

**Verification.** An independent exact verifier was validated on `T(13)`, `T(21)`, `T(31)`, `T(33)`.

So every strictly multiplier-invariant T(127) of order at least 6 is excluded; a generic T(127)
remains open.
