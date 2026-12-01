# State of play, and what would actually count as progress

## Known

- SAT is NP-complete (Cook 1971; Levin 1973).
- Nondeterministic time hierarchy: NP ⊊ NEXP. Deterministic: P ⊊ EXP.
- Ladner (1975): if P ≠ NP there are NP-intermediate languages — neither in P
  nor NP-complete.
- Mahaney (1982): if P ≠ NP, no NP-complete language is sparse, under many-one
  reductions. This is *not* equivalent to the circuit statement: sparse sets are
  a strict subclass of P/poly, so "no NP-complete language has polynomial-size
  circuits unless P = NP" is strictly stronger and is open (see
  `notes/05-conjecture-implications.md`).
- Karp–Lipton (1980): NP ⊆ P/poly implies PH = Σ₂. So a non-uniform algorithm
  for SAT collapses the polynomial hierarchy two levels.
- If P = NP then PH = P; the whole hierarchy collapses.

So P ≠ NP is the *weakest* of the natural separations one might hope to prove,
and it is the one nobody can prove.

## Where the lower bounds actually reach

| Statement | Status |
| --- | --- |
| PARITY ∉ AC⁰ | proved (Ajtai 1983; Furst–Saxe–Sipser 1984) |
| CLIQUE ∉ monotone P/poly | proved, exponential (Razborov 1985; Alon–Boppana 1987) |
| NEXP ⊄ ACC⁰ | proved (Williams 2011) |
| MA_EXP ⊄ P/poly | proved, non-constructively (Buhrman–Fortnow–Thierauf 1998) |
| NEXP ⊄ P/poly | **open** |
| NP ⊄ P/poly | **open** |
| an explicit function in NP with ω(n) gate lower bound against general circuits | **open** |

The best explicit general-circuit lower bound is linear up to a small constant:
`3.1n − o(n)` over the full binary basis (Li–Yang, STOC 2022), the refereed
record. A `4n − O(log n)` preprint (Mishra–Santhanam, ECCC TR26-260, Oct 2026)
is unrefereed and unverified here. Everything above linear is open. That gap —
linear to superpolynomial — is the entire distance to P ≠ NP.

**Correction (2026-12-02).** An earlier revision of this table said "NEXP ⊄
P/poly, proved by Buhrman–Fortnow–Thierauf 1998". That is wrong: BFT proved
`MA_EXP ⊄ P/poly`, and the corollary does not transfer. `MA_EXP` is not known
to sit inside `NEXP` — derandomising it would require enumerating `2^{2^{poly n}}`
random strings, beyond `NEXP` — so `NEXP ⊄ P/poly` remains open. It must remain
open: if it were known, Williams' `NEXP ⊄ ACC⁰` would follow trivially from
`ACC⁰ ⊆ P/poly`, and it did not exist as a triviality.

## What would count

In decreasing order of strength:

1. **A superpolynomial lower bound for an explicit function in NP against
   general circuits.** This gives NP ⊄ P/poly, hence P ≠ NP.
2. **A lower bound against a circuit class that provably evades the three
   barriers.** Williams' ACC⁰ result is the template; nobody has lifted it.
3. **A conditional theorem.** P ≠ NP from an assumption weaker than P ≠ NP, but
   one that is itself plausible and not known to imply P ≠ NP.
4. **A refutation of a barrier.** Exhibit a technique that does what the
   barrier says is impossible, e.g. a natural property that survives without
   breaking pseudorandom functions. This would be a result about the barrier,
   not about P vs NP, and would be major on its own.

What does **not** count, and is worth naming because it is what nearly all
attempts produce:

- A proof that relativises. Dead by Baker–Gill–Solovay.
- A proof that treats all functions uniformly and decidably from truth tables.
  Dead by Razborov–Rudich.
- A diagonalisation against a *particular* machine or a particular algorithm.
  The statement quantifies over all machines, so refuting one proves nothing.
- Numerical evidence. SAT solvers handle large instances and fail on structured
  ones; that says something about solvers, not about NP.

## Why a language model cannot settle this

Worth being blunt, because it is the honest answer to "can we prove it":

- The statement is quantified over all Turing machines and all constants. A
  finite search cannot discharge a quantifier that is not finite.
- Three barrier theorems are specifically designed to rule out the families of
  arguments that can be produced without new mathematics. Producing a proof
  requires an idea that is not in the literature, which is by construction not
  something that can be recalled.
- Formal verification does not help with discovery. Lean checks a proof once it
  exists; it cannot search a space of proofs of this size.

What a language model can do, and what this repository is:

- State the problem exactly, and formalise the part that is settled.
- Write down the barriers precisely enough that a proposed argument can be
  checked against them.
- Formalise known theorems (Cook–Levin, Ladner, Karp–Lipton) as a durable
  reference.
- Catch the specific error classes above in a proposed proof.

## Anthropic's VP ≠ VNP (November 2026)

An earlier revision of this file said "VP vs VNP is open". As of 2026-11-23
that needs qualification.

`github.com/anthropics/formal-math`, folder `vp-vnp`, holds *VP ≠ VNP over every
field*. The claim, as the folder's README states it:

- for every field, circuits computing the Hamiltonian cycle polynomial, and the
  permanent outside characteristic 2, require more than m^(c·(log m)^(1/3))
  gates for all large m;
- the same bound holds for approximating (border) circuits;
- hence VP ⊊ VNP, and VNP is not contained in the closure of VP.

What the source says about its own status: the result was found by an internal
research Claude model; the paper and the Lean 4 formalisation were both written
by AI models; **no human mathematician has checked the proof**; and

> Lean checks the proofs, but no machine checks that this file says what is
> claimed.

That caveat is the standard one for any large formalisation and is not specific
to this work: a proof assistant verifies inference, not the fidelity of the
formal statement to the intended theorem. What it removes is still worth a
great deal — gaps, hand-waving and "clearly" are exactly the failure modes that
kill sixty-page arguments. What remains possible is a formalised statement that
is weaker than, or different from, the prose claim. The repository mitigates
this by separating `Statement.lean` from the proofs and by re-checking with a
second, independently written kernel (nanoda) through its CI.

Verification, from that folder:

    lake exe cache get
    lake build
    lake env lean scripts/PrintAxioms.lean

with no axiom expected other than `propext`, `Classical.choice`, `Quot.sound`.

### Audit, 2026-12-02

A source audit was run. The artifact exists as described: commit `918c8e2`
(2026-11-23), 324 Lean files in `vp-vnp`, no `axiom`, `sorry`, `native_decide`,
`admit`, `opaque` or `constant` declarations outside the trusted
`Challenge.lean`. The definitions are the standard Valiant ones: `Computes` is
an arithmetic-circuit gate list, `VP`/`VNP` are the usual circuit classes, and
`MainTheorem` quantifies over every field via `CharP` with a concrete constant
`c = 1/1600²`. CI reports 9032 build jobs, with the comparator and the
independent `nanoda` kernel both accepting. I did not rebuild locally (73k lines
plus Mathlib).

None of the four failure modes in notes 22–23 is present: no axiom laundering,
no conclusion-as-hypothesis, no partial formalisation of the headline, no
degenerate model. The residual uncertainty is the one the source names: no human
has checked the prose-to-formal bridge, and Remark N.6 (a Mulmuley–Sohoni
consequence) is explicitly not formalised.

The strongest honest statement: **if Lean 4.33.1 + Mathlib + nanoda are
consistent, `VP ⊊ VNP` and `VNP ⊄ VPBar` over every field are proved in the
standard arithmetic-circuit model. What is not established is that the formal
statement is the theorem the paper intends.**

### What it does not do

- **It does not settle P vs NP.** Algebraic circuits are not Boolean circuits.
  VP ≠ VNP states nothing directly about P vs NP, and the source says so
  explicitly.
- **Nothing in it transfers to a Boolean development.** Different objects
  (algebraic circuit families, the permanent, the Hamiltonian cycle polynomial),
  a different barrier regime (the argument runs through Strassen's asymptotic
  spectrum, not relativisation or natural proofs), and the formalisation is
  built on Mathlib whereas this repository is dependency-free.

## On the other linked repository

`solved-conjectures` lists roughly a hundred problems with Lean status icons,
and imports "Anthropic's VP ≠ VNP theorem" as a standing axiom while stating
that it does not establish it. Given the above, that premise is not baseless —
but an imported unreviewed result is unreviewed at one remove, and the import
does not make the repository's own entries verified.

The status icons distinguishing "Lean-verified" from "no Lean verification" are
good practice, and the repository is candid that this is not peer review. Treat
it as a source of problems and formalisation scaffolding, not as a source of
results.
