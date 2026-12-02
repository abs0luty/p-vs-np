# 26 — Round seven: circuit bounds, proof complexity, and claims

## Circuit lower bounds: the 2026 status, and a correction to our own notes

Nothing refereed separates NP from P/poly, or P from NP. Every strong bound is for a restricted
model or for a class above NP.

| model | exact statement | status |
|---|---|---|
| AC⁰ | PARITY requires depth-`d` size `2^{Ω(n^{1/(d−1)})}`; tight | proved (Ajtai 1983; Furst–Saxe–Sipser 1984; Håstad 1986/87) |
| AC⁰[p] | for distinct primes `p ≠ q`, MOD_q requires depth-`d` size `2^{Ω(n^{1/(2d)})}` | proved (Razborov 1987; Smolensky 1987); fails for composite moduli |
| ACC⁰ | `NEXP ⊄ ACC⁰` (poly and quasi-poly); `NEXP ⊄ ACC⁰∘THR` quasi-poly; `NQP ⊄ ACC⁰∘THR` | proved (Williams 2011/2014; Murray–Williams 2018) |
| depth-2 THR | some `f ∈ E^NP` needs `THR∘THR` and `SYM∘THR` size `n^{2.5−ε}` | proved (Chen–Tal–Wang, STOC 2026); depth 2 only |
| monotone | `CLIQUE(n,k)` needs monotone size `n^{Ω(√k)}`, `3 ≤ k ≤ n^{1/4}` | proved (Alon–Boppana 1987, improving Razborov 1985); does not transfer — CLIQUE ∈ P |
| formulas | Andreev's function needs De Morgan size `n^{3−o(1)}` | proved (Håstad 1998); full basis record only `n^{2−o(1)}` (Nechiporuk 1966) |
| branching programs | deterministic `Ω(n²/log² n)`, nondeterministic `Ω(n^{3/2}/log n)` | proved (Nechiporuk 1966), unimproved ~60 years |
| general circuits | `3.1n − o(n)` over B₂, explicit `f ∈ P` | proved (Li–Yang, STOC 2022) — **refereed record** |
| general circuits | `4n − O(log n)`, same setting | preprint (Mishra–Santhanam, ECCC TR26-260, Oct 2026); unrefereed, proof not checked here |
| TC⁰ | no superpolynomial bound for any explicit function; even `NEXP ⊄ TC⁰` open | open (Tell 2017: a modest derandomisation improvement would give it) |
| NC¹ | no explicit function outside NC¹; `NC¹ ⊊ P` open | open |
| P/poly | `NP ⊄ P/poly` open; `MA_EXP ⊄ P/poly` unconditional; `NEXP ⊄ P/poly` open | open |

### Correction to notes 03 and 11

Both notes previously said `NEXP ⊄ P/poly` was proved by Buhrman–Fortnow–Thierauf (1998). **That
is wrong.** BFT proved `MA_EXP ⊄ P/poly`, and the corollary does not transfer: `MA_EXP` is not known
to be inside `NEXP`, since derandomising an exponential-time MA protocol would require enumerating
`2^{2^{poly n}}` random strings. `NEXP ⊄ P/poly` remains open.

The consistency check is decisive: if `NEXP ⊄ P/poly` were known, then Williams' `NEXP ⊄ ACC⁰`
would follow trivially from `ACC⁰ ⊆ P/poly`, and it would not have been a breakthrough. Both notes
have been corrected.

### What a P ≠ NP proof needs, and where the barriers bite

A sufficient route is `NP ⊄ P/poly`: a superpolynomial worst-case circuit bound for one explicit NP
function. (Strictly, `P ≠ NP` needs only a uniform separation; the circuit route is stronger, and
`NP ⊆ P/poly` is consistent with `P ≠ NP`, though by Karp–Lipton it collapses PH to Σ₂.)

* **Relativisation** (Baker–Gill–Solovay 1975) kills every argument valid under all oracles.
* **Natural proofs** (Razborov–Rudich 1997) bite the "most functions are hard" route, so a natural
  proof would also give average-case hardness. They do not bite AC⁰, monotone bounds, or Williams'
  method.
* **Algebrisation** (Aaronson–Wigderson 2008) kills algebraic extensions; Razborov–Smolensky
  algebrises, which is why the ACC⁰ technique stops at P/poly. Williams' method is neither
  relativising nor algebrising, but its hypothesis is implied by `P = NP`, so it cannot distinguish
  the worlds.

`P ≠ NP` is worst-case and does not require average-case hardness; cryptography needs
`DistNP ⊄ AvgP`, which is strictly stronger. Every row above except the general-circuit linear bound
is a restricted model, and that gap is the problem.

### 2024–2026

Refereed: `S₂E/1 ⊄ SIZE[2ⁿ/n]` (Chen–Hirahara–Ren, STOC 2024); advice-free `S₂E ⊄ i.o.SIZE[2ⁿ/n]`
(Li, STOC 2024; JACM 2026); `(AMEXP ∩ coAMEXP)/2^{n^ε} ⊄ SIZE[2ⁿ/n]` (Chen–Li–Liang, STOC 2025);
the depth-2 THR bound above (Chen–Tal–Wang, STOC 2026).

Unrefereed but named: `E^{prMA}` at `2ⁿ/n` (Ren–Williams, arXiv:2607.09963); a
Kabanets–Impagliazzo-style dichotomy (Chukhin–Gajulapalli–Golovnev–Mihajlin, arXiv:2611.07972);
Mishra–Santhanam above. Excluded: the claimed Oct 2026 ETH refutation, Arthanari's Lean P = NP, the
CBTM framework result, and Zenodo/viXra claims.

**No refereed 2024–2026 result changes P vs NP or breaches a barrier.**

## VP ≠ VNP: the artifact audit

The claimed Anthropic result was audited at source. It is a genuine formalisation of Valiant
`VP ≠ VNP`, not a claim about P vs NP, and the artifact says so explicitly.

* `github.com/anthropics/formal-math`, `vp-vnp`, commit `918c8e2` (2026-11-23), 324 Lean files,
  about 72.9k lines excluding the trusted `Challenge.lean`.
* `MainTheorem`: there is `c > 0` such that over **every field** (quantified via `CharP`), for all
  large `m`, every arithmetic circuit for the Hamiltonian-cycle polynomial — and for the permanent
  when `p ≠ 2` — has more than `m^{c·(log₂ m)^{1/3}}` gates. Concrete `c = 1/1600²`.
* Checked directly: no `axiom`, `sorry`, `native_decide`, `admit`, `opaque` or `constant`
  declarations outside `Challenge.lean`. CI reports 9032 jobs, with the comparator and the
  independent `nanoda` kernel accepting. I did not rebuild locally (73k lines plus Mathlib).

None of the four failure modes in notes 22–23 is present. The residual gap is **statement
fidelity**, not proof: no human has checked the prose-to-formal bridge, and Remark N.6 (a
Mulmuley–Sohoni consequence) is explicitly not formalised. Full detail in
[notes/03](03-state-of-play.md).

This is the contrast case to the round-five audits: a large, axiom-clean development whose README
and paper state their own scope honestly. The failure it avoids is not deception but overreach.

## Proof complexity: the implication structure, corrected

**Cook–Reckhow (1979).** A proof system is a polynomial-time verifier whose range is TAUT. Then
`NP = coNP` iff some proof system is polynomially bounded. Equivalently, `NP ≠ coNP` iff every proof
system has a superpolynomial lower bound on some tautology family.

**Correction to my own brief.** I asked the agent with "a superpolynomial Extended Frege lower
bound would imply `NP ≠ coNP`". That is **not** the theorem, and the agent caught it. The valid
direction is `NP ≠ coNP ⇒ EF is not p-bounded`. The converse fails because `NP = coNP` yields only
*some* p-bounded system: EF's p-optimality is open (Cook's conjecture). Krajíček–Pudlák (1989) show
every system is simulated by EF *plus that system's soundness axioms*, not by EF alone. So an EF
lower bound would refute Cook's conjecture and give `S¹₂ ⊬ NP = coNP`, not `NP ≠ coNP`.

Likewise a resolution lower bound for PHP_n is unconditional and says nothing about P vs NP: PHP has
polynomial-size Frege (Buss 1987) and EF (Cook–Reckhow 1979) proofs, so resolution hardness
separates proof systems, not complexity classes.

**The bounds.**

| system | family | bound | status |
|---|---|---|---|
| Resolution | PHP_n | `2^{Ω(n)}` (Haken 1985) | unconditional |
| Resolution | Tseitin/expander | `c^n`, `c>1` (Urquhart 1987) | unconditional |
| Resolution | random 3-CNF, large Δ | `2^{Ω(n)}` whp (Chvátal–Szemerédi 1988) | unconditional |
| Resolution | width→size | `L ≥ exp(Ω((W−W₀)²/n))` (Ben-Sasson–Wigderson 2001) | unconditional |
| tree-like Res | PHP_n | `2^{Ω(n log n)}` (Iwama–Miyazaki 1999) | unconditional |
| Cutting planes | clique–colouring | `2^{Ω((n/log n)^{1/3})}` (Pudlák 1997) | unconditional |
| Cutting planes | PHP_n | polynomial (Cook–Coullard–Turán 1987) | upper bound |
| Polynomial calculus | PHP | degree `⌈n/2⌉+1`, exponential size (Razborov 1998; IPS 1999) | unconditional |
| Depth-`d` Frege | PHP | `2^{n^{ε_d}}` (Ajtai 1988; Pitassi–Beame–Impagliazzo 1993; KPW 1995) | unconditional |
| Frege | PHP | polynomial (Buss 1987); best known lower bound quadratic | lower bound open |
| Extended Frege | PHP | polynomial (CR 1979); no superpolynomial bound known | open (Cook) |

None of the lower bounds is conditional. `NP ≠ coNP` would imply all of them nonconstructively.

**Lifting.** The 2019 paper is Göös–**Kamath**–Pitassi–Watson, *"Query-to-communication lifting for
P^NP"*, Comput. Complexity 28(1):113–144 (CCC 2017) — four authors, not three, as I had it. Its
proof-complexity applications are later (de Rezende et al., FOCS 2020; KRW composition, 2024;
Res(⊕) lifting, 2024). They separate named systems; none separates classes.

**The experiment.** An exact DPLL procedure with unit propagation emits a resolution refutation;
every resolvent is recomputed by an independent checker. On PHP_n:

| n | DPLL nodes | leaves | proof steps | distinct | max width |
|---|---|---|---|---|---|
| 4 | 47 | 24 | 318 | 250 | 7 |
| 5 | 239 | 120 | 1,844 | 1,209 | 11 |
| 6 | 1,439 | 720 | 13,200 | 7,332 | 16 |
| 7 | 10,079 | 5,040 | 109,787 | 52,947 | 22 |

All four refutations pass the checker exactly (13 tests, including rejection of tampered proofs).
Leaves are exactly `n!` and nodes `2n!−1` for this heuristic. The fit is
`log₂(steps) = 0.979·n log₂ n − 0.992·n + 4.44` (max residual 0.006), so growth is `2^{Θ(n log n)}`,
not `2^{Θ(n)}`.

That is the tree-like regime: the DPLL tree matches the Iwama–Miyazaki `2^{Ω(n log n)}` shape, while
Haken's `2^{Ω(n)}` is a floor on every general-resolution proof and is not what this measures. It is
also far from general-resolution optimality: Buss–Pitassi (CSL 1998) build `n³2^n`-clause
refutations — 43,904 at `n = 7`, already below 109,787 and growing as `2^n`. So the experiment
measures a valid tree-like family and the tree-like/general gap; it does not find minimum proofs, and
it says nothing about Frege, Extended Frege, or P vs NP.

**Not verified.** The original Cook–Reckhow text (paywalled; relied on secondary expositions);
Haken's literal constant; the exact `ε_d`; the "best Frege bound is quadratic" claim (secondary).

## pvsnp-lean, re-audited

The repository description now says "One Guarded NP Family Verified — 75/75 SAT PASS". At HEAD
`b97c975` the proofs are unchanged: "75/75" is a `by decide` count over a hardcoded list of
expected/reported labels, with the solver never replayed, and the repository still contains no `P`,
`NP`, `PolyTime` or `TuringMachine` definition. The guarded-family theorem is real but
family-restricted. Verdict unchanged; see the addendum in [notes/17](17-pvsnp-lean-audit.md).

## Conjecture repositories: what the checkmarks certify

Two agent-maintained collections were audited.

**`solved-conjectures`.** The legend is explicit: ✅ = "Fully Lean-verified", 🟢 = partial Lean plus
computer-assisted proof, 🟡 = partial Lean, ⬜ = none. `docs/lean-status.md` is candid: of 223 rows,
94 are complete, 42 partial, 87 not formalized. The README table has 191 entries (78 ✅, 8 🟢,
26 🟡, 79 ⬜).

Two ✅ entries were checked independently:

* **Batista / OEIS A398581** (Egyptian fractions). The claim: for admissible `k ≢ 1 (mod 5)`, the
  lexicographically first solution of `5/k = 1/x+1/y+1/z` uniquely maximises `z`. The shipped
  verifier reports `k = 1..1500`, 86 exceptions, all `≡ 1 (mod 5)`. An independent brute force for
  `k ≤ 300` (no pruning) confirms the lex-first solution is the unique `z`-maximiser for every
  admissible `k`, and the sole `k ≡ 1 (mod 5)` exception is `k = 11`. The Lean theorem states
  exactly this, with the admissibility premise as its own hypothesis.
* **McNamara–Steingrímsson Conj. 9.4.** The verifier reproduces
  `8,598,793,292,661 > 8,598,464,986,146 < 8,599,053,474,845`; an independent recomputation of the
  two downset polynomials and the assembly matches. The Lean theorem is the full negation, not a
  weakened version.

The Lean was **not** rebuilt: Mathlib is not vendored (6,798 files, 273 MB) and the build was out of
budget. Statements, absence of `sorry`, and a repo-wide zero-`axiom` check were done instead.

Caveat: ✅ certifies the headline theorem only. Several packages bundle supplementary claims that
are not formalised, so the uniform mark slightly overstates a package.

**`broken-conjectures`.** Result 1 (distance energy, GERAD G-2009-64) was checked: the exact-rational
verifier passes, and the Lean proof concludes the negation of the stated conjecture. All six
verifiers run in about four seconds. The README labels its own Python-only entries plainly.

**P vs NP relevance: none.** The Steinke–Zakynthinou entry is a sample-complexity / learning result
(proper randomized learners for thresholds with bounded CMI), with no polynomial-time requirement
and no circuit or communication lower bound. It is not a complexity-class statement.

**Correction to the audit's wording.** The agent described `solved-conjectures`' instruction to
assume "Anthropic's VP ≠ VNP theorem" as a "fabricated algebraic-complexity premise". "Fabricated"
is wrong: the artifact exists, is machine-checked, and was audited in this note with no failure
modes found. It is genuinely algebraic (Valiant) complexity, not P vs NP, and adopting it as a
standing assumption is a scope decision, not a fabrication.

## Sweep, 25 November – 2 December 2026

**No new refereed result and no verified resolution claim.** Two new self-posted proofs appeared;
neither survives inspection. One refereed proof-complexity paper is relevant but claims nothing
about P vs NP.

| date | venue / ID | claim | artifact | verdict |
|---|---|---|---|---|
| 25 Nov | Zenodo 24547646 (Islam) | "theorem-grade proof" of P ≠ NP; SAT ∉ P in Lean | 2 Lean files (445 + 11,127 lines) | **partial formalisation**: the conclusion is never stated |
| 30 Nov | Zenodo 24703009 (Storm) | P = NP via a "receiver criterion" | 460-page PDF, no code | **conclusion-as-hypothesis** |
| 26 Nov | Zenodo 24570933 (Smith) | "progress toward P = NP" | PDF | self-declares P vs NP open — not a claim |
| 28 Nov | Zenodo 24631151 (Rouschev) | all seven Millennium problems | workbook | not auditable |
| 1 Dec | Zenodo 24704151 (Towell) | 37 checked Lean lemmas | Lean | all finite circuit-size lemmas, no separation |
| 1 Dec | GitHub cosmosgeek0/P-vs-NP | restricted circuit manuscripts | PDF + checks | README: unrestricted case outside scope |
| 1 Dec | GitHub joshlf/pnp | relativised counterexample | Lean | README: P vs NP not resolved here |
| 27 Nov | arXiv 2611.37552 | constructive adversaries for Frege/Res | — | **refereed (CCC 2026)**; proof complexity, no P-vs-NP claim |
| 25 Nov | arXiv 2611.34803 | `AC⁰ ⊄ BQAC⁰/qpoly` | — | circuit lower bound (quantum), not a resolution claim |

### The Islam artifact: the purest partial-formalisation specimen yet

Read at source: `PNP_Identity_Part_CC.lean` (445 lines) and `PNP_Normal_Form_Paper_v1_16_0_CC.lean`
(11,127 lines). Grep finds `axiom`, `sorry` and `native_decide` only inside comments. There is no
axiom laundering and no `sorry`. The defect is logical:

* `Sep M := ¬∃ A c k, ∀ x, Clean M A c k x` (read: "M ∉ P") and `SATinP := InP satLang`, so the
  headline bridge `sep_tmlang_iff : Sep (TMLang L) ↔ ¬InP L` is definitional unfolding.
* `the_faces_of_sat_not_in_p` is a **conjunction of six biconditionals** `¬SATinP ↔ X`, each `X` a
  De Morgan restatement. The file's own header says "`¬ SATinP` and `P_ne_NP` are never stated
  alone."
* The only implication *to* the conclusion is
  `the_posit_is_every_exit : ((NothingEscapes (Rec TMSAT) → NothingEscapes TMSAT) → ¬SATinP)`, whose
  hypothesis is proved elsewhere to be **equivalent to** `¬SATinP`. Circular.
* The "vacant seat" lemma is applied to Boolean negation, which has no fixed point — vacuous.
* `the_domain_holds_both` exhibits "one separated, one not" using size-0 toy machines — model
  degeneracy.
* The two files do not import each other, so the identity file is not standalone. Not built.

So: correct formal content, headline absent from it. That is the third failure mode in its purest
form — the scaffolding is checked and the conclusion is never asserted.

### The Storm artifact

A 460-page PDF with no code. The structure is `P = NP` iff a "receiver criterion" holds, with the
polynomial construction and readout cost explicitly left as an open obligation. The conclusion is
put into the hypothesis.

### Corroboration of the pequalnp picture

The live `pequalnp.com/feed.atom` in this window contains only finite circuit-size lemmas — gate
counts for 5×5 and 6×6 tables, at most 10 gates. There is no separation statement. That matches the
independent audit of the repository.

### Sources checked

arXiv cs.CC recent (89 entries over the window; 2 Dec not yet announced at 23:09 UTC) and full-text
searches for "P = NP", "P versus NP", "P vs NP"; the Zenodo API and each record's PDF/Lean files;
Hexagon; viXra `all` and `dsalg`; GitHub repository search; `pequalnp.com` feed, papers and board.
The Islam Lean files were read, not kernel-checked.

## Range avoidance and the 2026 lower-bound technique

**Ren–Williams** (ECCC TR26-118; arXiv:2607.09963, 10 Jul 2026). Theorem 1.1: there is
`f ∈ E^{prMA}/1` requiring circuits of size `Ω(2ⁿ/n)`; the same for `smart-E^{prMA}/1`. `prMA` is a
promise-MA oracle (non-interactive, polynomial witness and randomness, perfect completeness,
soundness 1/2), `/1` is one advice bit. Theorem 1.2 is the algorithmic form: for every `d` there is
a deterministic polynomial-time `A` with a `prMA` oracle and one advice bit that, for infinitely many
`n`, given any size-`n^d` circuit `C`, outputs `y ∉ Range(C)` and is smart. The lower bound is
existential and the algorithm is infinitely-often; the paper does not spell out whether Theorem 1.1
is almost-everywhere.

This is **not a new size bound**: Chen–Hirahara–Ren (STOC 2024) already had `Σ₂E` and `S₂E/1` at
`2ⁿ/n` infinitely often; Li (STOC 2024) removed the advice for `S₂E` almost everywhere; Chen–Li–Liang
got `AMEXP/2^{n^ε}`. Ren–Williams moves the class to Merlin–Arthur with a promise-MA oracle and one
advice bit, using smart queries.

**Jeřábek–Korten is an attribution, not a joint paper.** Jeřábek (APAL 129 (2004) 1–37) proved the
reduction in bounded arithmetic; Korten (FOCS 2021) translated it. Exact form:
`Avoid ∈ FP^NP iff E^NP ⊄ i.o.-SIZE[2^{o(n)}]`. For a class `C` containing `AC⁰` (Huang–Li–Zhong,
ITCS 2026): for every `ε > 0`, `C-Avoid[n, n^{1+ε}] ∈ FP^NP` iff `E^NP ⊄ i.o.-C-SIZE[2^{o(n)}]`.
Mechanism: a GGM tree composes `C`; outputs have low `C`-complexity; an NP oracle extracts a
non-output. Hypotheses: `C ⊇ AC⁰`, stretch `n → n+1`, lower bound is infinitely-often and for
`E^NP`.

**Ghentiyala–Li–Stephens-Davidowitz** (ECCC TR25-210, STOC 2026). Every decision problem efficiently
reducible to `Avoid` lies in `AM ∩ coAM`; formally `prBPP^Avoid ⊆ prAM ∩ prcoAM`, even for promise
problems and randomized adaptive reductions (v2 replaced an incorrect proof). Hence if `Avoid` were
NP-hard, `NP ⊆ AM ∩ coAM` and PH collapses. It does not unconditionally prove `Avoid ∉ NP`; `Avoid`
is a search problem, so the shorthand needs care. It also gives a randomized reduction from `Avoid`
to TFNP succeeding with probability `1 − 1/poly`.

**PCP.** Ren–Williams use the PCP theorem so that the raw witness is encoded as a prefix of the PCP;
reconstruction is prefix-by-prefix, lands in `FP^{prMA}`, and makes only smart queries. That is what
lets the oracle be `prMA` rather than something stronger.

**Formalisation scoping.** Our `Circuit` syntax is fanout-free — a formula — so `SIZE[2ⁿ/n]` in the
published results (general fanout circuits) is not faithfully expressible without a DAG constructor.
`Avoid` itself is definable: add `evalFin`, `CircuitVec := Fin m → Circuit`, `Range`, `AvoidSol`, and
the counting lemma (`m > n` forces some `y` outside the range). The missing infrastructure is oracle
machines, `E`/`E^NP`/`FP^NP`, advice, `AM`/`prMA`, and `i.o.`/`a.e.`. Ordered landings: (1) the
finite `Avoid` definitions and the counting lemma; (2) `HasCircuitSize`, `InSIZE`, `Eventually`,
`InfinitelyOften`, `RequiresSize`; (3) abstract `InE`, `InENP`, `AvoidInFPNP`, `InAM`, `InCoAM`,
`InEprMA1` and the statements `JKStatement`, `RWStatement` (statable, unproved); (4) the GGM tree and
the Jeřábek–Korten reduction lemma; (5) oracle/advice/prMA infrastructure; (6) proofs. For merely
stating the theorems, only (5) is missing. The real obstruction for Ren–Williams is the PCP theorem;
the JK reduction is the most tractable piece.

### The finite layer, formalised

`PVNP/Avoid.lean` (323 lines) now formalises the finite core:

* `CircuitVec m := Fin m → Circuit`, `evalVec`, `Range`, `AvoidSol f y := ∀ x, f x ≠ y`, and
  `Avoid f := ∃ y, AvoidSol f y`.
* `allAssign n : List (Fin n → Bool)` with `allAssign_length : (allAssign n).length = 2^n` and
  `allAssign_complete : x ∈ allAssign n`.
* `diagAssign_not_mem : ys.length < m → diagAssign ys ∉ ys` — the pigeonhole principle, proved
  constructively by diagonalising at coordinate `i`.
* `avoid_of_two_pow_lt : 2^n < m → Avoid f`, for every `f : (Fin n → Bool) → (Fin m → Bool)`.
* `avoid_mono` (monotone in the output length) and `not_avoid_of_le : m ≤ n → ∃ f, ¬ Avoid f`.
* Asymptotic vocabulary: `Eventually`, `InfinitelyOften`, `HasCircuitSize`, `InSIZE`,
  `RequiresSize`, `nearMax`; `JKStatement` and `RWStatement` as `Prop` definitions with opaque
  class fields, since `FP^NP`, `E^NP` and `E^{prMA}/1` are not formalised. They are statements, not
  axioms.

Footprints: `avoid_of_two_pow_lt` is `[propext, Quot.sound]`; `diagAssign_not_mem` is `[propext]`;
`JKStatement`/`RWStatement` have none. No `sorry`, no `axiom`, no `native_decide`.

**Correction to my brief.** I wrote that "if `m ≤ 2^n` nothing is forced". That is wrong. The domain
`(Fin n → Bool)` has `2^n` elements and the codomain `(Fin m → Bool)` has `2^m`; if `n < m` then
`2^n < 2^m`, so no function is surjective and `Avoid` holds for *every* `f`. The sharp threshold is
`m > n`. Conversely if `m ≤ n` the projection onto the first `m` coordinates is a surjection, so
`Avoid` fails for some `f`. The module proves the sufficient condition `m > 2^n` by diagonalisation,
and the counterexample at `m ≤ n`; it does not formalise the sharp `m > n` case, which needs
codomain enumeration rather than the diagonal.

## Correction: our circuit class is formulas, not P/poly

The same audit found that `PVNP/Tseitin.lean`'s `Circuit` is fanout-free: `and`/`or`/`not` take
sub-*trees*, so shared sub-circuits are duplicated in `numGates`. The predicate formerly called
`PPoly` was therefore polynomial-size **formulas**, not P/poly.

This has been fixed: the predicate and its theorems are renamed `PFormula`, the docstrings state that
`PFormula ⊆ P/poly`, and the Karp–Lipton hypothesis in that module is now labelled as the stronger
`NP ⊆ P/formula`. The implication to `PH = Σ₂` survives because `P/formula ⊆ P/poly`.

A faithful `P/poly` now exists too. `PVNP/CircuitDAG.lean` (1163 lines) adds a netlist syntax
`Gate`/`Netlist` with absolute-position references, total left-to-right evaluation
(`evalListAux`, `evalList`, `eval`), a well-formedness predicate (`WellFormedAt`,
`WellFormedFrom`, `WellFormed`), and `numGates` counting `const`/`and`/`or`/`not` with inputs free.

`PPoly L` is then stated over netlists: for every `n`, a non-empty well-formed netlist with
`numGates ≤ a*(n+1)^d`, inputs `< n+1`, computing `L` on all length-`n` inputs. Proved:
`PPoly_congr`, `PPoly_compl`, `PPoly_and`, `PPoly_or`; the non-vacuous instances `PPoly_firstBit`
and `PPoly_allBits`; and the embedding

```
ofCircuit C := ⟨emit C 0⟩
ofCircuit_numGates : (ofCircuit C).numGates = C.numGates
ofCircuit_eval     : (ofCircuit C).eval σ = Circuit.eval σ C
PFormula_to_PPoly  : PFormula L → PPoly L
```

The translation duplicates nothing: `emit` is post-order with absolute references, so a shared
sub-formula becomes a shared gate. This is the faithful circuit form.

**The Karp–Lipton fragment now exists over the faithful predicate.**
`PVNP/KarpLiptonDAG.lean` (208 lines) restates the whole chain with `PPoly` from `CircuitDAG`:

* `NP_subset_PPolyDAG : Prop := ∀ L, InNP L → PPoly L`;
* `NP_subset_PPolyDAG_coNP`;
* `InCoNP_subset_Sigma2_DAG`;
* `pi2_universal_of_netlists` — every `Π₂` language is a polynomial-bounded universal quantifier
  over a fixed polynomial-size netlist family, under `NP ⊆ P/poly`;
* `KLVerificationDAG` and
  `karp_lipton_of_verification_DAG : KLVerificationDAG → NP_subset_PPolyDAG → PH_eq_Sigma2`.

The hypothesis is genuine P/poly: the witness carries gate bounds, well-formedness, the input bound
and non-emptiness, and `numGates` counts a shared gate once. The port is otherwise the same proof
skeleton as the formula version. Footprints are `[propext, Classical.choice, Quot.sound]`, identical
to the pre-existing file.

The original `KarpLipton.lean` keeps the formula version, which is the stronger hypothesis; the DAG
module is the faithful one, and `karp_lipton_of_verification_DAG_of_formula` connects them. What is
still missing in both is `KLVerification` itself: no circuit-evaluation machine and no
self-reduction, so the verification step remains a hypothesis.

## MCSP in Lean: definition, verifier, and conditional membership

`PVNP/MCSP.lean` (844 lines) now carries the full reduction to a verifier interface.

**Faithfulness note and the netlist version.** `PVNP/MCSP.lean` quantifies over the fanout-free
`Circuit` syntax, so it is the minimum-*formula*-size problem, a restricted variant of MCSP.
`PVNP/MCSPDAG.lean` (805 lines) restates it over the faithful netlists of `CircuitDAG`:

* `MCSPDAG n s tt` — a non-empty, well-formed netlist with `numGates ≤ s`, inputs `< n`, computing
  the truth table;
* `mcspDAG_mono`, `mcspDAG_lookup_upper : MCSPDAG n (6·2^n) tt`, `mcsp_to_mcspDAG` via `ofCircuit`;
* a codec (`encN`/`parseN`/`decodeNetlist`, roundtrip `decodeNetlist_enc`), the witness form
  `mcspDAG_iff_witness`, and `mcspDAGLang_iff_verify`;
* `mcspDAG_inNP_of_verifier`, conditional on `MCSPDAGVerifierPolyTime` and `MCSPDAGShortWitness`.

Two findings are worth recording. First, the netlist predicate is genuinely different from the
formula one: `MCSPDAGToMCSP` is **refuted** (`MCSPDAGToMCSP_refuted`). Constants change the
zero-input case — `mcspDAG_zero_iff : MCSPDAG 0 s tt ↔ 0 < s`, because `[const true]` is one gate —
whereas `mcsp_zero_false` holds for formulas. And `MCSPDAG 1 1 [true,true]` holds via `[const true]`
while `¬ MCSP 1 1 [true,true]` for formulas. Netlists are strictly more expressive at a fixed budget.

Second, the polynomial witness bound does not port verbatim. `numGates` counts only non-input gates,
so a fixed instance admits arbitrarily long witnesses (`[inp 0, inp 0, …]`) and `encN` is unbounded.
A short witness needs a canonicalisation that deletes unreferenced input gates and renumbers the
references; that is not formalised, so it is a named obligation rather than a hidden gap.

**Encoding.** A truth table on `n` inputs is a `BinStr` `tt`; `numOf n σ` reads the first `n` bits
of `σ` LSB-first, and `bitOf tt i` is the `i`-th bit. `MCSP n s tt` holds iff some `Circuit` has
`numGates ≤ s`, every `InpMember` index `< n`, and `eval σ C = bitOf tt (numOf n σ)` for all `σ`.

**Definitions.** `numOf`, `ttCircAux` (lookup decision tree), `MCSP`, `encNat`, `takeUnary`,
`encC`/`parseC`/`decodeCircuit`, `encInst`/`decInst`, `inputsLt`, `tableEq`, `MCSPLang`,
`mcspVerify`, and `MCSPVerifierPolyTime := PolyTime2 mcspVerify`.

**Proved.**

* Combinatorics: `numOf_lt`, `numOf_congr`, `eval_ttCircAux`, `ttCircAux_inp`,
  `ttCircAux_gates`, `mcsp_mono`, `mcsp_zero_false`, and
  `mcsp_lookup_upper : MCSP n (6 * 2^n) tt` for `n > 0`.
* Codec: `decodeCircuit_enc : decodeCircuit (encC C) = some C`, the parsing lemma `parseC_enc`, and
  `encC_length` — linear in `numGates`.
* Witness form: `mcsp_iff_witness`.
* Verifier: `decInst_spec`, `inputsLt_correct`, `tableEq_correct`, `tableEq_iff_mcsp`,
  `mcspVerify_eq_true_iff`, and the polynomial witness bound `mcsp_witness_bound`:
  the witness length is at most `50 * (|x| + 1)^2`.
* The key statement:
  `mcsp_verify_iff : MCSPLang x ↔ ∃ w, w.length ≤ 50*(x.length+1)^2 ∧ mcspVerify x w = true`.
* `mcsp_inNP_of_verifier (h : MCSPVerifierPolyTime) : InNP MCSPLang`.

**What is conditional.** `MCSPVerifierPolyTime` asserts `PolyTime2 mcspVerify`, i.e. an explicit
`Machine 2` that decodes an instance and a circuit code and evaluates the circuit in polynomial time.
The relation, the decoder, the checker correctness and the polynomial witness bound are all proved;
only the machine-level interpreter is missing — the same class of gap as `MachineToCircuit` in the
Cook–Levin file. It is a `Prop` hypothesis, not an axiom.

Footprints: `mcsp_mono`, `decInst_enc`, `inputsLt_correct`, `mcspVerify_eq_true_iff` are
`[propext]`; `mcsp_lookup_upper`, `encC_length`, `tableEq_correct`, `tableEq_iff_mcsp`,
`mcsp_witness_bound` are `[propext, Quot.sound]`; `decodeCircuit_enc`, `parseC_enc`,
`mcsp_iff_witness`, `mcsp_lang_iff_verify`, `mcsp_verify_iff`, `mcsp_inNP_of_verifier` are
`[propext, Classical.choice, Quot.sound]`. No new axioms, no `sorry`.

## Meta-complexity claims: all conditional

| claim | assumptions | conclusion | status |
|---|---|---|---|
| Goldberg–Juvekar–Kabanets, ECCC TR26-091 (Jun 2026) | subexp-secure iO; no infinitely-often subexp-optimal proof system | subexp-gap implicit MCSP and Total-Learn are NP-hard under randomized poly-time *half-Levin* reductions; poly-gap versions provably not NP-hard under subexp-time Levin reductions | conditional, non-constructive |
| Hirahara–Ilango, FOCS 2025 | subexp-secure NIWI for SAT; coNP needs subexp-size nondeterministic circuits a.e.; `P^{NP/poly}` needs `Ω(2ⁿ/n)`-size circuits a.e. | constant-gap MCSP NP-hard under deterministic quasipoly-time nonadaptive Turing reductions | conditional |
| Ilango, SICOMP 55(3) 2026 | random-oracle model | whp `P/poly` many-one reduction SAT → `MCSP^O`; hash instantiation gives candidate unrelativized reductions | model-relative, candidates only |
| Austrin–Risse, arXiv:2311.12994 | none | SoS degree `Ω(s^{1−ε})` to certify "no size-`s` circuit"; no low-degree SoS proof of `NP ⊄ P/poly` | unconditional, SoS-specific |

**Status of MCSP.** Under standard definitions, `MCSP ∈ NP` (the circuit is the witness), base
NP-hardness is open, it is `SZK`-hard under `≤BPP_T`, and restricted variants (DNF-MCSP/MCSP*) are
unconditionally NP-hard. No standard assumption is known under which base MCSP is NP-complete.

The failure-mode check: GJK26's assumptions jointly imply `NP ⊄ io-SIZE[2^{n^{o(1)}}]` and PKE;
HI25's assumptions are near-maximum circuit lower bounds of the kind at issue. So the
"conclusion-as-hypothesis" reading is not a defect of the papers — they say they are conditional —
but it does mean none of them is a step toward an unconditional separation.

## pequalnp-proofs: what a 219-million-line Lean corpus establishes

`open-goat/pequalnp-proofs` is the public AI attempt behind `pequalnp.com`: a desk hands an agent
one Lean statement ("gap") at a time, and every submission is one file, one theorem.

**Scale.** 85,662 Lean files, about **219.9 million lines**; 84,277 under `Outside/`. The public
snapshot of 2026-12-01 23:51 UTC lists **129,413 units**: 81,709 checked (+46 surplus), 37,794
refuted, 9,221 conjectures, 689 retired, 0 blocked. By kind: 122,982 helper, 6,294 known, 137 case.

**The definition layer is real.** `lean/PEqualNP/Defs/` is 93 files and 9,135 lines: Mathlib
`Turing.FinTM2`; `ComputableInTime`/`ComputableInPolyTime`; `P`, `NP` (verifier plus
polynomial-length witnesses), `PolyTimeReducible`, `NPHard`, `NPComplete`; `coNP`, `EXP`, `NEXP`;
straight-line circuits with AND/OR/NOT/MOD/MAJ, `SIZE`, `PPoly`, `AC⁰`, `ACC⁰`, `TC⁰`; `MCSP`,
`PartialMCSP`; resolution and PHP; GCT expressions; SAT. Non-vacuity is checked rather than
asserted: `∅ ∈ P`, `univ ∈ P`, `P ⊆ NP`, `SAT` NP-complete, `EXP ⊄ P`. No `axiom`, `opaque`,
`unsafe` or `initialize` in the definitions.

**The checker is unusually strong.** `CheckLemma.lean` replays every project constant through the
kernel at trust level 0, permits only `propext`, `Classical.choice` and `Quot.sound`, elaborates the
statement against Mathlib plus the definitions root only, refuses redeclarations, and hashes the
verifier. The audit built the pinned Lean 4.36.0 + Mathlib `fc4f59e` (5,167 jobs) and ran it:
`ACCEPTED (check): PEqualNP.Outside.L_lib_3394; axioms []` over 2,147 constants, and
`ACCEPTED ... L_gct_144; axioms [propext, Quot.sound]`. Across all 84,277 `Outside/` files: zero
`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `opaque`.

**The PR stream is machine traffic.** 136,059 PRs: 68,619 merged, 13,483 open, 53,957 closed
unmerged. A sample of the 30 newest: each adds one file and edits none, 29 are `V_` value steps and
one an `L_pcx`, median 4,841 added lines, all created within eight minutes by nine handles, with
bodies that are exactly `Lease: <uuid>` and commit messages equal to the gap id. 73,708 of the
84,277 files use `decide +kernel`; 48,227 exceed 100 KB; the largest hit the 512 KiB cap.

**What is actually closed.** 81,709 checked units, of which 55,196 are `L_`, 25,253 `V_`, 1,260
core. **No checked unit has an `R_` artifact** — reductions do not count as closing their parents.
Refutations (37,794) leave no file; they are recorded only in the snapshot. Only **nine units
mention P vs NP**, all conditional or equivalences. `L-meta-687` proves `LgpInP ↔ P = NP`, a
characterisation, not a decision. The one literal goal, `L-alg-001: SAT ∈ P`, is a conjecture with
four attempts. The hard queue (`&hard=1`) returns `null`; the live desk serves finite meta units.

**Verdict.** The README's disclaimer is honest — "No statement here says that P versus NP is
settled" — and none of the four failure modes is present. The risk is rhetorical: the site's framing
of finite circuit facts as part of a "P ≠ NP search" overstates, and its own note concedes that the
linear bound "does not bear on superlinear circuit lower bounds". A separation would have to be
posted and proved as a new unit; nothing in the 119,503 closed units is on such a path.

What it is, is a very large corpus of individually machine-checked finite lemmas behind a checker
built to resist the failure modes this project has been auditing. That is a real artifact, and it is
not a step toward P vs NP.

**Not verified.** The full 119k units were not re-run; snapshot counts lag the repo by about 45
minutes; GitHub search counts are approximate; the Lean kernel itself is trusted.

## Exact circuit sizes for small functions

The MCSP work prompted a direct computation: what are the exact minimum circuit sizes of Boolean
functions on few variables?

**Conventions.** Free: the `n` inputs, their negations (so `2n` literals) and the constants `0,1`.
Each 2-input AND, 2-input OR and unary NOT costs 1; fanout is allowed; no feedback. A secondary
"free-NOT" model counts NOT as 0 and is exactly the AND-inverter-graph measure of OEIS A401174.

**Class counts.** `n = 3` has **14 NPN classes**, not 22. 22 is the **NP** count (input permutations
and negations, without output negation); the brief's "22" was the cost-invariant classification.
`n = 4` has 222 NPN and 402 NP classes (both verified). In every resolved case `cost(f)=cost(¬f)`,
so the NPN class minima are unambiguous.

**`n = 3`, exact for all 256 functions.** Counted model: the cost histogram is

| cost | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| functions | 8 | 24 | 64 | 30 | 80 | 32 | **0** | 18 |

so `C(3) = 7`, attained by `18/256 = 7.03%`, with mean `848/256 = 3.3125`. The zero at cost 6 is not
an artefact: a complete BFS at depth 6 (6,693,886 states, 7,384,035 total) adds **no** new function,
and the 18 remaining functions form three input orbits (sizes 8, 2, 8) with verified 7-gate circuits.
Free-NOT: `8, 24, 64, 30, 104, 8, 18`, so `C(3) = 6` there.

The NPN minima are `2,1,2,2,3,2,2` (counted) and `2,1,2,2,4,1,2` (free-NOT). The 22 NP-class
histograms are `3,2,4,2,5,3,3` and `3,2,4,2,6,2,3` respectively.

**`n = 4`, exact through cost 5.** Counted: `10, 48, 256, 940, 2048, 5248` functions at costs
`0..5` (8,550 in total); **56,986 functions have cost ≥ 6 and are unresolved**. NPN class minima
`2,1,2,7,7,20` cover 39 classes; 183 of 222 remain unresolved. Free-NOT: `10, 48, 256, 940, 2336,
6464`, with 55,482 unresolved. The depth-5 levels were fully expanded (24.9M counted states, 70 s;
3.47M free-NOT states, 19 s), so every cost ≤ 5 is certified.

**Comparison with the published AIG table.** OEIS A401174 gives, for `n = 4`, `10, 48, 256, 940,
2336, 6464, 10616, 18984, 17680, 7882, 320` — `C(4) = 10`, `320/65536 = 0.4883%` attaining it, mean
`457206/65536 = 6.9764`, with four classes at cost 10 (Schroeppel's). The independent BFS reproduces
entries 0–5 and the class counts exactly; entries 6–10 are cited, not reproved. Our free-NOT `n = 3`
row matches the published row exactly.

The two measures genuinely differ from cost 4 onward: `n = 3` cost 4/5 is `80/32` counted versus
`104/8` free-NOT; `n = 4` cost 4 is `2048` versus `2336` and cost 5 is `5248` versus `6464`. Knuth's
formula-size measure is a third thing again (NOT free, no fanout), with maxima 9 at `n = 3` and 15 at
`n = 4`; it is not comparable to circuit size.

**Not certified.** All `n = 4` counted costs ≥ 6, hence `C(4)`: the search gives `C(4) ≥ 6`, and
`C(4) ≥ 10` if the published AIG maximum is combined with counted ≥ AIG. Parity4 has a verified
10-gate counted circuit.

**Correction.** The brief said "22 classes for `n = 3`"; that is the NP count. The NPN count is 14.
