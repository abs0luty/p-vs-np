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
