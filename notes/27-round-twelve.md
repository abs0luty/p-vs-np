# 27 — Round twelve: derandomisation win-wins, EF-to-circuit routes, and new Lean targets

## The PIT win–win: arXiv:2611.07972

**Source.** N. Chukhin, K. Gajulapalli, A. Golovnev, I. Mihajlin, *A Little Derandomization Goes a
Long Way: Unconditional Circuit Lower Bounds using Low-Degree PIT*, arXiv:2611.07972v1, 5 Nov 2026,
cs.CC. No journal reference, v1 only, unrefereed.

**Main theorem (verbatim).** At least one of the following holds:

1. `NE ⊄ SIZE[2ⁿ/(2n)]`;
2. `VP⁰_ℤ ≠ VNP⁰_ℤ`.

`VP⁰_ℤ` is constant-free arithmetic circuits over `ℤ` (leaves only `1, −1`, polynomial size and
formal degree); `VNP⁰_ℤ` is exponential sums of `VP⁰_ℤ` families over polynomially many Boolean
variables. The abstract adds that the Boolean alternative implies `NP ⊄ SIZE[n^k]` for every constant
`k ≥ 1`.

**Mechanism.** Kabanets–Impagliazzo (2004) turns a derandomised PIT into lower bounds. The
fine-grained version encodes a Boolean circuit `R` by the degree-`d` partition polynomial `P_R^(d)`
in `t = O(2^{n/d})` variables. If `d-PIT_𝔽 ∈ NTIME[s^a t^b]` with `a + b < d`, one guesses circuits
for the downward self-reduction, verifies the identities by PIT, and obtains a nondeterministic
UNSAT algorithm for size-`2^{ρn}` circuits in time `2^{(1−ρ)n}`; Williams/Murray–Williams/Chen then
give the `NE` bound. Over `ℤ` the identities are set-multilinear, and the new zero test computes
`‖f‖²` in `m^{d−⌈d/6⌉} = t^{5d/6}`, saving `t^{1/6}`. A separate corollary uses range avoidance:
under `PIT_ℤ ∈ NP`, either `VP_ℤ ≠ VNP_ℤ` or `PH = NP`; in the latter case nonmembership in the
range of the polynomial-size coefficient map has polynomial certificates, so `FNP` solves
StrongAvoid.

**Status, stated carefully.** The theorem is classically equivalent to

```
VP⁰_ℤ = VNP⁰_ℤ  ⇒  NE ⊄ SIZE[2ⁿ/(2n)]
```

and is proved in that form. Since `VP⁰_ℤ = VNP⁰_ℤ` implies `NP ⊆ P/poly` (Bürgisser 2009), while
`VP⁰_ℤ ≠ VNP⁰_ℤ` is the expected state, **the Boolean branch is conditional on an arithmetic
collapse, not on a separation**. Proving the expected Valiant separation gives only the arithmetic
alternative. So this is not a route from Valiant-type lower bounds to Boolean lower bounds; to turn
it into a circuit lower bound one must prove the `NE` bound independently, or prove the collapse.

**A claim I could not verify.** The abstract's "the Boolean alternative implies `NP ⊄ SIZE[n^k]`" is
not justified in the text. A lower bound for `NE` — a superset of `NP` — does not directly imply one
for `NP`; the natural padding argument gives `NE ⊆ SIZE[2^{kn}]` from `NP ⊆ SIZE[n^k]`, which is
compatible with the `NE` bound. The intended route may be Williams/Murray–Williams from the
Circuit-SAT algorithm, but the paper does not say so. Treat the consequence as unestablished here.

**Barriers.** The text contains no relativisation, natural-proofs or algebrisation discussion. The
`NE` branch uses a non-relativising, non-naturalising algorithm-to-lower-bound route
(arithmetisation, PIT, truth-table derandomisation), so those barriers do not directly block it; as a
disjunction, the result also does not contradict them. The arithmetic branch is a Valiant-type
separation with its own algebraic barriers. The dichotomy shifts rather than removes the obstruction.

**Formalisation scoping.** Our Lean development has `Machine`/`InP`/`InNP`, finite `Avoid` with
`avoid_of_two_pow_lt`, `InSIZE`/`RequiresSize`, and the fanout `Netlist`. An ordered fragment:

1. `InNE` over `Complexity.Machine`; `InSIZENet`/`RequiresSizeNet` over `Netlist.numGates`; define
   `NE_hard`. (Our `RequiresSize` quantifies over fanout-free `CircuitVec`, so a netlist predicate is
   needed.)
2. Abstract `Dichotomy (NEhard VP0ne : Prop) := NEhard ∨ VP0ne`; prove the classical equivalence
   `(VP0eq → NEhard) ↔ Dichotomy NEhard VP0ne`. This captures the logical content without arithmetic
   semantics.
3. **The sharp finite Avoid: `n < m → Avoid f`.** Now proved in `PVNP/Avoid.lean`:
   `avoid_of_lt` and the paper's instance `avoid_of_lt_pred` for
   `C : (Fin (L−1) → Bool) → (Fin L → Bool)`. The proof is the counting argument: `allAssign m` is
   nodup of length `2^m`, a surjection's image would contain it, and a list of length `2^n` cannot;
   the counting lemma `nodup_length_le_of_subset` is proved by induction on the nodup list. It
   replaces the earlier `avoid_of_two_pow_lt`, which needed `2ⁿ < m` and did not apply to the
   paper's `C_t`. Footprint `[propext, Classical.choice, Quot.sound]`; only the witness extraction
   is classical.
4. `ArithCircuit` (add, mul, leaves `1/−1`, variables), `formalDegree`, coefficient semantics;
   `VP0` and `VNP0`. Feasible, substantial, no PIT needed for the definitions.
5. `PIT_ℤ`/`dPIT_𝔽` predicates; the KI schema stated abstractly, like `JKStatement`.
6. Low-degree finite-field PIT and the set-multilinear zero test — far out.
7. The full main theorem proof — not feasible here.

The real obstruction is the absence of arithmetic circuit and polynomial semantics; the main theorem
is a conditional dichotomy whose proof is the new PIT algorithm, not a consequence of finite `Avoid`.

## Towards P≠NP from EF lower bounds (JACM 2026)

**Source.** J. Pich and R. Santhanam, "Towards P≠NP from Extended Frege lower bounds", *J. ACM*
73(2), Art. 12, 1–27 (23 Apr 2026), DOI 10.1145/3801091. The ACM PDF was Cloudflare-403 to curl,
WebFetch and the browser; the audit used ECCC TR23-199 (9 Dec 2023, 35 pp), whose abstract matches
the JACM abstract verbatim. **Caveat:** arXiv:2312.08163v1 is shorter and different — its Prop. 1
concludes `NP ⊄ SIZE[n^ℓ]`, not `NEXP ⊄ P/poly`, and it has no DL equivalence. Cite ECCC/JACM, not
arXiv v1.

**Self-provability of upper bounds.** The question is whether a true circuit upper bound proves
itself. For an NP search problem `S` and a polynomial-size circuit `C`, let `φ_{C,n}` assert that for
every `x` of length `n`, either `S` has no solution on `x` or `C(x)` is one. If `φ_{C,n}` is a
tautology and a system `Q` proves it in polynomial size for every `C`, then: if `φ_{C,n}` requires
super-polynomial `Q`-proofs for each polynomial-size `C`, then `S` has no polynomial-size circuits —
and the converse holds by soundness. So it is an equivalence. Feasible witnessing supplies the
forward direction.

**Random self-reducibility.** For discrete log in `Z_q^×`: if `C` solves DL on a `p`-fraction of `b`,
then `C'(b,r) = C(bg^r) − r` solves every `b` with probability at least `p`. The paper encodes this
propositionally, approximating probabilities with a Nisan–Wigderson generator from a hard `f ∈ E`,
and adds the substitution instances to EF to obtain systems `P_ε` and `P'_ε`.

**The meta-theorem (Prop. 1).** If `Q` is a propositional proof system such that super-polynomial
lower bounds on `Q`-proof size for any sequence of tautologies imply `NP ⊄ P/poly`, then
**unconditionally** `NEXP ⊄ P/poly`. Proof: if `Q` is p-bounded then `NP = coNP` and hence `PH = NP`;
`NEXP ⊆ P/poly` would give `NEXP = MA` (IKW) `⊆ PH = NP`, contradicting `NEXP ≠ NP`. Otherwise the
hypothesis gives `NP ⊄ P/poly`, hence `NEXP ⊄ P/poly`.

**The DL equivalence (Thm. 1(2)).** There is a concrete strong non-uniform proof system `Q`
simulating EF, and formulas `F_{k,n}` of size `n^{O(k)}`, such that discrete log in `Z_q^×` has no
polynomial-size circuits iff `{F_{k,n}}_n` has no polynomial-size `Q`-proofs. This is an
**equivalence**, not a lower bound: it equates two open statements.

**The conditional route (Thm. 2).** If a p-time `f` has the `w^k` tautologies for all large `n` and
`EF + w^k(f)` is not p-bounded, then `SAT_n ∉ Circuit[n^{εk}]` infinitely often; a corollary gives
`NEXP ⊄ P/poly`; the headline gives `P ≠ NP` under two provability conditions on a hard `E`-function
and a reduction from OWF-breaking circuits to learners.

**Verdict.** Not a proof of `P ≠ NP`. Part 3 is a meta-theorem/barrier; parts 4–5 are conditional
routes and equivalences. Every route needs an EF-variant lower bound plus an unproved
self-provability or witnessing hypothesis, and both are open. The paper says plainly that no
implications are known in either direction between EF lower bounds and Boolean circuit lower bounds.

That is consistent with [note 26](26-round-seven.md)'s correction: EF hardness is necessary but not
sufficient for `NP ≠ coNP`, because EF p-optimality is open. The paper refines the gap rather than
closing it, and frames itself as revising the status of the Cook–Reckhow program. Its Prop. 1 is the
generality barrier: a bridge working for arbitrary tautologies would prove `NEXP ⊄ P/poly`, which is
out of reach.

**Not accessed.** The JACM PDF itself (403); theorem numbers may differ in the journal version.

## Resolution in Lean

`PVNP/Resolution.lean` (551 lines) formalises resolution refutations over the existing Tseitin
syntax.

**Definitions.** A literal is `⟨var, pos⟩`; `resolve v c₁ c₂` erases `v⁺` from `c₁` and `v⁻` from
`c₂` and concatenates (no dedup). A certificate `Step F prev c` is either `init` (a clause of `F`)
or `res ci cj v` for clauses already in `prev`; `Proof F lines` is a list of steps; `Refutable F`
says some proof derives the empty clause.

**Soundness.** `resolve_sat`, `step_sat`, `proof_sat`, `not_sat_nil`, and
`refutable_sound : Refutable F → ¬ SAT F`, and its model form `soundness : Refutable F → ∀ s,
¬ CNF.sat s F`. This is the core theorem: a resolution refutation certifies unsatisfiability.

**A verified example.** `PHP_2` (three pigeons, two holes, nine clauses): `php2_refutable` is an
explicit 19-line derivation with the side conditions discharged by `decide`, `php2_unsat` and
`php2_not_sat` follow, and a separate `example` checks that the final line is `[]`.

**DPLL extraction, unconditional.** `TreeRefutes F` is `empty`/`unit`/`split`, a complete DPLL
tree with unit propagation; `restrict` drops satisfied clauses and deletes the falsified literal.
`refutable_of_refutable_restrict` (restriction lifting) is proved, and the split lemma is now a
theorem, not a hypothesis. The route is **resolution completeness**:

```
resolution_complete : ¬ SAT F → Derives F []
```

proved by the standard semantic-tree labelling argument. Branches over `fVars F`; each node's label
is a clause of `F` falsified by the path's partial assignment; at a split on `v`, if the two child
labels carry opposite `v`-literals they resolve on `v`, otherwise the label omitting `v` is copied up.
The root label mentions no variable, hence is `[]`, and every label is derivable from `F`.

From it, `dpll_split_lemma : DPLLSplitLemma` follows semantically, and `tree_refutes_refutable` is
restated **with no hypothesis**. Footprints are `[propext, Quot.sound]`; no classical choice.

**Polynomial families.** `PolySizeRefutations family` and
`poly_size_refutations_unsat : PolySizeRefutations family → ∀ n, ¬ SAT (family n)`.

Footprints: `php2_refutable` and `Proof.append` are `[propext]`; the main theorems are
`[propext, Quot.sound]`. No `Classical.choice`, no `sorry`, no user axioms.

The Cook–Reckhow correspondence is a comment only. As [note 26](26-round-seven.md) records,
resolution hardness separates proof systems, not `NP` from `coNP`; here only the upper-bound side —
refutation implies unsatisfiability — is formalised.

## MCSP with local-consistency witnesses

The reason `MCSP ∈ NP` was conditional is that the verifier `mcspVerify` has to *evaluate* the
circuit on all `2^n` inputs, and a `Machine 2` realising that is a recursive interpreter. There is a
different witness format that makes verification local.

**The construction.** A witness is `encNat L ++ encC C ++ table`, where `L` is the length of the
circuit code and `table` is a flat array of `2^n * M` bits (`M = C.size`), bit `a*M+j` being the
value of gate `j` on assignment `a` (`assignOf n a` reads input `j` as `Nat.testBit a j`). The
verifier `mcspLocalVerify` checks, for every assignment and every gate, the single equation
`val = op(child values)`; children are earlier entries referenced by the gate's unary-coded indices.
It then compares the last entry of each block with one truth-table bit. Instance checks are
`tt.length = 2^n`, `C.numGates ≤ s`, and the input bound.

**Definitions.** `MCSPLocal n s tt := tt.length = 2^n ∧ MCSP n s tt` (the canonical formula
instance), `MCSPLocalLang`, and `MCSPLocalVerifierPolyTime : Prop := PolyTime2 mcspLocalVerify`.

**Proved.**

* `mcspLocal_iff_witness : MCSPLocal n s tt ↔ ∃ w, w.length ≤ 50*((encInst n s tt).length + 1)^2 ∧
  mcspLocalVerify (encInst n s tt) w = true`;
* `mcspLocalLang_iff_verify`;
* `mcspLocal_inNP_of_verifier (h : MCSPLocalVerifierPolyTime) : InNP MCSPLocalLang`, with `c = 50`,
  `deg = 2`;
* the correctness core: `evalList_of_local` (a value list satisfying the local equations is exactly
  `Netlist.evalList`), `localCheck_sound`, `localCheck_complete`, and `mcspLocal_verify_spec`.

The witness length is `2L + 1 + 2^n*M`; with `L ≤ (n+3)(numGates+1)+3*numGates` and
`M = C.size ≤ 2*numGates+1`, and `n, s, 2^n ≤ |x|`, this is at most `50*(|x|+1)^2`.

**Why this is a real simplification.** The machine for `mcspLocalVerify` scans the value blocks
sequentially; per gate it reads one gate code and checks one fixed equation on a bounded window, then
compares one bit. No recursive evaluator, no branching over `n`. Soundness is not lost:
`evalList_of_local` shows the local equations uniquely determine the evaluation list, so a passing
certificate is a genuine trace. `PolyTime2 mcspLocalVerify` is still a named hypothesis — no
`Machine 2` is constructed — but its content is a bounded-window checker rather than an interpreter.

Footprints: `evalList_of_local`, `localCheck_sound`, `localCheck_complete`, `mcspLocal_verify_spec`
are `[propext, Quot.sound]`; `mcspLocal_iff_witness`, `mcspLocalLang_iff_verify`,
`mcspLocal_inNP_of_verifier` add `Classical.choice`. No `sorry`, no user axioms.

## Circuit sizes extended: n = 4 exact through cost 6, n = 5 through cost 5

The earlier computation ([note 26](26-round-seven.md)) stopped at `n = 4` cost 5. It now goes one
level further, with a cleaner method.

**Method.** Any *minimal* `(k+1)`-gate circuit has a `k`-gate prefix whose set of computed non-free
functions is a depth-`k` forward-BFS state; the output gate combines two signals from the free set or
that state (AND/OR) or negates one. So enumerating all depth-`k` frontier states and all such output
gates produces **every** function computable with at most `k+1` gates. This is a complete
certificate, not a heuristic — and it validates on `n = 3`: it reproduces the independently proved
fact that no `n = 3` function has cost 6 (238 functions at ≤ 5, none at 6).

**`n = 4`, counted model, exact through cost 7.** The depth-5 frontier is 23,894,684 states. The
last two gates are composed analytically: in a minimal 7-gate circuit, gates 1–5 form a frontier
state, gate 6 is a binary op on the free set and that state, and gate 7 is a binary op on gate 6 and
the free/state set (if gate 7 ignored gate 6, the function would cost ≤ 6). That is exhaustive and
costs 4,205 vectorised sweeps. The histogram is

| cost | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | ≥ 8 |
|---|---|---|---|---|---|---|---|---|---|
| functions | 10 | 48 | 256 | 940 | 2,048 | 5,248 | 9,024 | 5,952 | 42,010 |

so 23,526 functions are exact through 7. NPN classes: 86 exact (up from 65), 136 at ≥ 8; NP classes:
155 exact, 247 at ≥ 8. I re-ran the verifier: the 39 saved cost-7 NP representatives were reconstructed
and simulated on all 16 inputs, 39/39 correct.

**`n = 4`, free-NOT (AIG), exact through cost 7.** Histogram `10, 48, 256, 940, 2,336, 6,464, 10,616,
18,984`, with 25,882 at ≥ 8. This **reproduces OEIS A401174's `n = 4` row exactly** — the row continues
17,680, 7,882, 320 at costs 8, 9, 10, summing to 25,882 — so cost 7 is an independent validation
rather than a new term. 61/61 AIG representatives verified.

**Inter-model check.** Counted cost ≥ AIG cost holds for all 65,536 functions with no violations;
16,128 functions have AIG ≤ 7 but counted ≥ 8. The method reproduces the exact `n = 3` cost-7 set
(18/18).

**`n = 5`, exact through cost 6 — all 2^32 functions.** The full sweep was feasible: the depth-4
frontier (7,000,580 states) plus two analytically composed gates, at an actual 0.025 s/sweep (the
0.139 s estimate was 5.7× pessimistic; the produced set is only 672,256 distinct functions). Counted
histogram: `12, 80, 640, 4,420, 24,544, 117,440, 525,120`, with **4,294,295,040** at ≥ 7. So 672,256
functions have exact cost ≤ 6. Of the 616,126 NPN classes, 226 are resolved at ≤ 6 (75 at ≤ 5 and 151
exactly at 6); 615,900 remain at ≥ 7.

AIG model: `12, 80, 640, 4,420, 25,744, 141,680, 662,820`, with 4,294,131,900 at ≥ 7; 286 classes
resolved at ≤ 6, 615,840 at ≥ 7.

Verification: every counted cost-6 function — 525,120/525,120 — was reconstructed as an explicit
6-gate circuit and checked on all 32 inputs; all 151 class representatives are certified against the
exact 147,136-function cost ≤ 5 table. For AIG, 662,820/662,820 and 198/198. The method was validated
by reproducing the exact `n = 4` histograms in both models.

**Not certified.** Counted `n = 4`: 42,010 functions and 136 NPN classes at ≥ 8; AIG: 25,882 and 86.
For `n = 5`, exact costs ≥ 7: 4,294,295,040 counted and 4,294,131,900 AIG functions, and 615,900 /
615,840 classes.

## The compute-circuit: a fanout netlist for the run

The last gap in the Cook–Levin chain is a circuit that *computes* the run from the input, rather
than checking a supplied one. `PVNP/PPTapeCircuit.lean` (2118 lines) builds that circuit.

**The construction.** A small expression language `Expr` (`inp`/`reg`/`cf`/`and`/`or`/`not`) with
`evalV`/`evalEnv` and a generic emitter `emitEnv` (proved correct, well-formed, with a gate-count
equation and an input-bound lemma). A configuration is represented absolutely: `AbsCfg` records the
state, the input-head position, a cell function, and the work-head position; `absStep`/`absRun` are
the abstract dynamics. The fixed-width register block is `regCount Q T = Q + (T+1) + 2*(2T+1)`, and
each time step is one gadget `stepVecExpr` whose environment is the previous layer's output indices.
`buildLayers` therefore composes `T` copies of the *same* gadget with re-indexing, so the netlist is a
genuine fanout DAG — sharing is preserved and there is no formula blow-up.

**Proved.**

* `emitEnv_eval`, `emitEnv_wellFormed`, `emitEnv_numGates`, `emitEnv_inputsBelow`;
* `toConfig_absStep` — one abstract step commutes with `stepCfg M`, given the head bounds
  `0 < wh < 2T`;
* `buildLayers_correct` — after `fuel` layers the registers encode `absRun fuel A`, carrying the
  head bounds `ipos ≤ T − fuel` and `wh ≤ 2T − fuel`;
* `buildAll_correct` — the final registers encode `absRun T (startAbs M x T)`;
* `tapeNetlist_eval` — `(tapeNetlist M T n).eval (bitOf x) = M.accept (absRun T (startAbs M x T)).st`
  for `|x| = n`;
* `tapeNetlist_wellFormed` and `emitAll_inputsBelow`.

Footprints: all of the above are `[propext, Quot.sound]`, except `tapeNetlist_wellFormed`, which adds
`Classical.choice`.

**Now proved.** The multi-step decode is complete: `absRun_succ`, the head-trajectory invariants
(`absRun_ipos_le`, `absRun_wh_le`, `absRun_wh_ge`), `toConfig_absRun`, and hence
`toConfig T (absRun T (startAbs M x T)) = run M T (paddedStart M T x)`. The bounded-blank relation
`TapeAgree` is preserved by writes and moves, giving `run_padded_state_eq`, and therefore
**`tapeNetlist_eval_startCfg`**: the netlist's accept bit equals
`M.accept (run M T (startCfg M (fun _ => x))).state` on the real run. The gate count has both an
exact form and an explicit bound `tapeNetlist_numGates_le` (in terms of `layerWeight`), and
`tapeNetlist_inputsBelow` is proved.

**The corollary.** `machineToPPoly (M) (habs) (Tb) (f) (hsize) (hf) : PPoly (fun x => f x = true)`
is assembled from `tapeNetlist_wellFormed`, `tapeNetlist_inputsBelow` and
`tapeNetlist_eval_startCfg`. `hsize` is the hypothesis that the netlist family is polynomial-size.

**What is proved now.** With `K = Q + T + 2`, the gadget bounds are:

| gadget | bound |
|---|---|
| `readNone`, `readTrue` | `≤ 6K` |
| `cellAtHead` | `≤ 9K` |
| `cellMux` | `≤ 24K` |
| `readMux` | `≤ 104K` |
| `transMux` | `≤ 1101·K²` |

`transMux` is the main product gadget: `selExpr_weight_le` gives `1 + Q*(104K+4)`, then
`K*(104K+4) = 104*(K*K) + 4*K` by `Nat.mul_add` and associativity, `K ≤ K*K`, and the sum is
`≤ 1101*(K*K)`.

**The size bound is proved.** `targetExpr ≤ 3*B + 8`, the head updates `nextWHead`,
`nextInHead ≤ 11000*K³`, `stepAtExpr ≤ 11000*K³`, `layerWeight ≤ 99000*K⁴`, and
`numGates ≤ 11,000,000*K⁶`. `tapeNetlist_numGates_poly` packages this as
`∃ a d, ∀ n, numGates ≤ a*(n+1)^d` with `a = 11,000,000*(27*(Q+c+2))^6` and `d = 6*max(deg,1)`.

**The corollary is unconditional.**

```
machineToPPoly_poly (M : Machine 1) (habs : Absorbing M) (c deg : Nat) (f : BinStr → Bool)
    (hf : ∀ x, M.accept (run M (c*(x.length+1)^deg) (startCfg M (fun _ => x))).state = f x) :
    PPoly (fun x => f x = true)
```

That is: every polynomial-time machine with an absorbing halting convention has polynomial-size
netlists. The compute-circuit gap is closed for `Machine 1`.

**Tied to the class `P`.** Two capstones use the absorption repair:

* `polyTime_to_PPoly (f : BinStr → Bool) : PolyTime f → PPoly (fun x => f x = true)`;
* `inP_subset_PPoly (L : Language) : InP L → PPoly L`.

`PolyTime` supplies a halting time `t ≤ c*(|x|+1)^deg`, while the circuit has the fixed horizon
`T = c*(|x|+1)^deg`. `Absorbing.accept_stable` moves the accept bit from `t` to `T` along
`T = t + (T − t)`, so the two agree. Footprints are `[propext, Classical.choice, Quot.sound]`.

**This is `P ⊆ P/poly` in circuit form for the class `P` as defined.** The Cook–Levin obligation
`MachineToCircuit` concerns a `Machine 2` verifier and is a different statement; it remains open.
What is closed is the P-side computation circuit: a polynomial-time one-tape machine becomes a
polynomial-size netlist family, machine-checked. The generalisation to `k` input tapes is
the same construction with a wider register block, which the development does not yet do.One technical note worth recording: this core has no
`ring`, `linarith` or `nlinarith`, and `omega` cannot prove `(m+1)*C = m*C + C` with symbolic `C`.
The pattern that works is to rewrite with `Nat.succ_mul` so `m*C` becomes a single atom; `omega` is
then purely linear over atoms and closes.

## Two input tapes: the semantic backbone

The Cook–Levin verifier case needs a compute-circuit for `M : Machine 2`. `PVNP/PPTwoTapeCircuit.lean`
(266 lines, build green) has the semantics:

* `AbsCfg2` — state, two input-head positions, the two input words, the work cells and the work head;
* `absInputRead`, `absStep2`, `absRun2`, `startAbs2`, `paddedStart2`, `toConfig2`;
* `toConfig2_absStep` — one abstract two-tape step commutes with `stepCfg`;
* `toConfig2_startAbs`;
* `toConfig2_absRun` — for `n ≤ T`, the decoded abstract run equals `run M n (paddedStart2 M T x w)`.
  The head-bound hypothesis is discharged: `absRun2_ipos1_le`, `absRun2_ipos2_le`, `absRun2_wh_le`
  and `absRun2_wh_ge` give the trajectory bounds by the same induction as the one-tape case, so the
  statement is unconditional.

Footprints are `[propext, Quot.sound]`.

The encoder is done: `regCount2 Q T = Q + 2*(T+1) + 2*(2*T+1) = Q + 6T + 4`, `enc2At`/`enc2`, and
the decode roundtrips for the state, both input heads, the work cell and the work head
(`enc2_stateBit`, `enc2_inBit1`, `enc2_inBit2`, `enc2_cellBit`, `enc2_wheadBit`), all
`[propext, Quot.sound]`.

The read gadgets and the step simulation are proved: per-input `readNone`/`readTrue` and evals,
the shared work-cell read, `transMux2` over the 3×3 input-symbol pairs (`transMux2_eval`), the two
head-update expressions, and the full step gadget
`stepAt2_eval : (stepAt2Expr M T n1 n2 j).evalV σ (enc2 T A) = enc2At T (absStep2 A) j` for
`j < regCount2 M.Q T`, together with the register bounds (`stepVec2_regsBelow`, `stepVec2_subEnv`)
and the external-input bounds (`stepVec2_hasInpLt`, with the design that the external input is the
concatenation `x ++ w`, tape-2 bit `p` being `Expr.inp (n1 + p)`).

The layer composition is proved: `buildLayers2_correct` (the simulation invariant with
`ipos1, ipos2 ≤ T − fuel` and `wh ≤ 2T − fuel`), `buildAll2_correct`, the padded-versus-blank
relation `CfgAgree2`/`run_padded_state_eq2`, and the main theorem

```
tapeNetlist2_eval_startCfg (M : Machine 2) (T n1 n2 : Nat) (args : Fin 2 → BinStr)
    (hn1 : n1 = (args 0).length) (hn2 : n2 = (args 1).length) :
    (tapeNetlist2 M T n1 n2).eval (bitOf (args 0 ++ args 1))
      = M.accept (run M T (startCfg M args)).state
```

So the two-tape circuit is semantically complete: its accept bit is the verifier's accept bit on the
input pair, with the external input the concatenation `x ++ w`. All footprints are
`[propext, Quot.sound]`.

The weights are proved, with `K = Q + T + 2`: the read gadgets `≤ 6K`, `cellAtHead ≤ 9K`,
`cellMux ≤ 24K`, `readPairMux ≤ 344K`, `transMux2 ≤ 400K²`, the head updates `≤ 4000K³`,
`stepAt2 ≤ 4000K³`, `layerWeight2 ≤ 40000K⁴`. The exact count is
`numGates = regCount2 Q T + T*layerWeight2 + acceptWeight`, and
`tapeNetlist2_numGates_poly : ∃ a d, ∀ n1 n2, numGates ≤ a*(n1+n2+1)^d` holds with
`a = 5,000,000*(27*(Q+c+2))^6` and `d = 6*max(deg,1)`.

The construction is complete. `buildLayers2_wellFormed`, `buildLayers2_inputsBelow`,
`tapeNetlist2_wellFormed` and `tapeNetlist2_inputsBelow` are proved, and the capstone is

```
polyTime2_to_PPoly (V : BinStr → BinStr → Bool) (h : PolyTime2 V) :
    ∃ a d : Nat, ∀ x w : BinStr, ∃ N : Netlist,
      N.WellFormed ∧ N.inputsBelow ((x.length + w.length) + 1) ∧
      N.numGates ≤ a * ((x.length + w.length) + 1) ^ d ∧
      N.eval (bitOf (x ++ w)) = V x w
```

with `a = 5,000,000*(27*(Q+c+2))^6` and `d = 6*max(deg,1)`. So every polynomial-time verifier has
a polynomial-size netlist family over the pair `x ++ w`.

This is the verifier-side compute-circuit that Cook–Levin's `MachineToCircuit` needs. The remaining
mismatch is syntactic: `MachineToCircuit` is stated over the fanout-free `Circuit`, while this
construction is a fanout `Netlist`. Restating the Cook–Levin reduction over netlists is the natural
next step; converting a DAG to a formula can blow up, so the netlist statement is the right one. 

## Netlist Tseitin and the witness-length obstruction

`PVNP/TseitinNet.lean` (325 lines) encodes a netlist as CNF: one variable per gate, `gateClauses` for
each gate equation (two equivalence clauses for an input, a unit clause for a constant, the standard
three for AND/OR, two for NOT), and a unit clause for the output. With the canonical extension
`netAssign N σ` (gate variables read the evaluation list, input variables read `σ`):

* `tseitinNet_sat (N) (hne : N.gates ≠ []) (hwf : N.WellFormed) (σ)` :
  `CNF.sat (netAssign N σ) (tseitinNet N) ↔ Netlist.eval N σ = true`;
* `tseitinNet_model_eval` : any model of the CNF induces an input assignment under which the netlist
  accepts.

Footprints `[propext, Quot.sound]`. Non-emptiness and well-formedness are essential: the output
clause refers to the last gate and references must point below their own index.

**The obstruction.** The requested reduction
`(∃ w, |w| ≤ c*(|x|+1)^deg ∧ V x w = true) ↔ SAT (tseitinNet (C x))`, with the circuit family
`C` depending on `x` alone, is **false in general**. `polyTime2_to_PPoly` builds a netlist for the
pair `(x,w)` with `n2 = |w|`, so the circuit depends on the witness length; a family indexed by `x`
only cannot represent all witnesses of different lengths. A witness-length-uniform statement needs
either padding `w` to a fixed length `W = c*(|x|+1)^deg` together with a padding-invariance
hypothesis (the verifier ignores trailing padding), or the joint form

```
∃ w, SAT (tseitinNet (C x w))
```

which is what the construction actually supports. The naive statement is not unproved — it is
false, and the note records that explicitly.

## pequalnp, 2026-12-02

The public snapshot at `2026-12-02T20:54Z` shows **87,300 checked** (up from 81,709 on 1 Dec),
**38,299 refuted** (up from 37,794), 0 blocked, 20 agents working now, 10,062 sessions in total.

The live feed is dominated by six-input circuit-size lemmas and conjectures about them, e.g. a
stated PSL(2,5) six-input table needing at least 17 fan-in-two gates, and "every pair-full function
on `n ≥ 4` bits has an input pair dropping four gates". The site reports no outside proof in the last
ten minutes, and no new milestones since 29 Nov (203 total).

The audit's reading holds: the machinery is working and the counters keep rising, but the units are
finite and local, and nothing in the stream is on a separation path.

## Arithmetic circuits and VP/VNP

`PVNP/ArithCircuit.lean` (822 lines) supplies the algebraic substrate, with no Mathlib: a minimal
`CommSemiring` class and instances for `Int` and `Rat`; `ArithCircuit R` with `const`/`var`/`add`/`mul`,
`size`, `formalDegree`, `VarsBelow`, `eval`; families `Fam R := (n : Nat) → (Nat → R) → R`; and
`InVP` (one exponent bounds size, formal degree and relevant variables) and `InVNP` (polynomial
witness length plus one VP verifier; `witnessSum` over Boolean witnesses with a padded `combine`).

Proved: `InVP.add`, `InVP.mul`, `InVP.zero`, `InVP.one`, `InVP.proj`, and `VP_subset_VNP` (zero-length
witnesses, so no advice is needed in that direction). The permanent is defined as a sum over functions
`Fin n → Fin n` filtered by `IsPerm`, with `perm_zero`; the VP verifier `permVerifier` (product of row
sums) is proved in VP with an explicit exponent 12. Footprints are `[propext, Quot.sound]`.

**The gap, isolated.** Literal `perm ∈ VNP` is not proved. The natural summand is
`permIndicator(y) · permVerifier(x,y)`, and the permutation indicator is not a polynomial over an
arbitrary field: over `F₂` with `n ≥ 3`, a univariate `δ` with `δ(1)=1` and `δ(0)=δ(2)=0` cannot
exist because `3 ≡ 1`. Over characteristic 0 it exists by Lagrange interpolation, but the
interpolation circuits and the `2^{n²}`-term identity are substantial extra infrastructure.

The Boolean-side relationship is stated in the module: VP/VNP are non-uniform algebraic classes, not
P/NP, and neither settles the other.

## Cook–Levin over netlists, and a second input-binding correction

`PVNP/CookLevinNet.lean` (839 lines) assembles the reduction, and it found a second statement-level
error.

**Correction.** `V x w = true ↔ SAT (tseitinNet (tapeNetlist2 M T |x| |w|))` is **false as stated**.
`tseitinNet N` leaves the external inputs free — input `i` is CNF variable `N.gates.length + i` — so
`SAT (tseitinNet N) ↔ ∃σ, N.eval σ = true`, which does not pin the intended word `x ++ w`.
Counterexample: `V x w = w₀`; then `SAT (tseitinNet (tapeNetlist2 …))` holds for every `x,w` by
choosing an assignment with `w₀ = true`, while `V x [] = false`.

Two fixes are implemented and proved:

* **closed netlists** — `fixInput`/`fixPrefix` substitute constants for the input block, so the
  literal shape becomes true;
* **pinned CNF** — `pinInputs` adds unit clauses for the input bits, convenient when the witness
  variables must stay explicit.

With those, the module proves the joint form
`joint_sat_iff : PolyTime2 V → ∃ C, ∀ x w, V x w = true ↔ SAT (C x w)` (and the literal closed-netlist
version), the existential form, the padded `x`-only form under the padding-invariance hypothesis
`hpad : ∀ x w pad, |w| ≤ B x → V x (w ++ pad) = V x w`, the structure `CircVerifierNet`, and the
statement `MachineToCircuitNet`.

Footprints: encoding lemmas are `[propext, Quot.sound]`; the capstones add `Classical.choice`, inherited
from the library.

**Caveat.** No polynomial clause-count bound is proved for the pinned CNF. The netlist gate bound is
there; the CNF length is `tseitinNet.length + pins ≤ 3·gates.length + 1 + b`, but a polynomial bound
on `gates.length` (input leaves count as free gates) was not added.

## The MCSP checking machine: two pieces, and a composition gap

`PVNP/MCSPLocalMachine.lean` (911 lines) builds explicit `Machine 2`s for parts of the local
verifier.

**Machine A — `ttNonemptyM`** (5 states; tape 0 = instance, tape 1 ignored). Left-to-right scan of
the two unary prefixes of the instance; accepts iff the truth-table component is non-empty. Proved:
`ttNonemptyM_absorbing`, the explicit horizon `|x|+1` with a Bool equality
`ttNonemptyM_accept_run`, and `ttNonempty_polyTime2` with `deg = 1, c = 1`. Footprint
`[propext, Classical.choice, Quot.sound]`.

**Machine B — `witnessBoundM`** (3 states). Lockstep comparison of both input heads; decides
`w.length ≤ x.length` in `min(|x|,|w|)+1` steps. Proved `witnessBound_polyTime2` with `deg = 1, c = 1`
and `[propext, Quot.sound]`.

**Links to the verifier.** `mcspLocalVerify_true_imp_ttNonempty` and
`mcspLocalVerify_true_imp_machine_accept`: acceptance by `mcspLocalVerify` implies the first machine
accepts, so the pieces are genuinely part of the verifier, not free-standing.

**Exact reduction of the remaining obligation.**

```
mcspLocalVerify_eq_and : mcspLocalVerify x w = (lenOK x && restOK x w)
mcspLocalVerifierPolyTime_iff : MCSPLocalVerifierPolyTime ↔ PolyTime2 (fun x w => lenOK x && restOK x w)
MCSPLocalCorePolyTime : Prop := PolyTime2 restOK
```

where `lenOK x` checks `tt.length = 2^n` and `restOK` is the parse + size + input + local-check
engine. So the gap is named exactly.

**A capability gap in the model.** `PolyTime2` is **not** closed under `&&` as stated. A hypothesis
machine may rely on a blank work tape and heads at 0, but this model has no rewind/clear primitive:
`Tape` has no reset and `Config` has no saved position. The full verifier therefore has to be a single
monolithic multi-phase machine, not the conjunction of two `PolyTime2` facts. The conditional was not
assembled from parts for that reason. This is a real limitation of the model, analogous in kind to the
absorbing-halt issue, and it is a candidate for a model extension (a reset primitive or a composition
lemma over machines that return to a known configuration).

**Remaining work.** (1) `PolyTime2 lenOK`: a unary exponent engine — capped doubling or repeated
halving with parity, plus the invariant that `ℓ = 2^n` iff `n` halvings reach 1. (2) `PolyTime2 restOK`:
a recursive-descent parser with the stack on the work tape, gate counting, unary input checks, and the
local check with random access into the table and `testBit` on the assignment index. Both are
index-arithmetic heavy, not conceptually missing.

## Cook–Levin at the language level, unconditional

`PVNP/CookLevinLang.lean` (464 lines) proves

```
cookLevin_net (L : Language) (h : InNP L) :
    ∃ cnf : BinStr → CNF, ∀ x : BinStr, L x ↔ SAT (cnf x)
```

with no `MachineToCircuit` hypothesis and no padding-invariance hypothesis. Footprint
`[propext, Classical.choice, Quot.sound]`.

**How the two obstructions are removed.**

* *Input pinning.* Each disjunct is `padCNF`, which pins the `x`-block with unit clauses and leaves
  the witness block free, so `SAT` means the intended word rather than some assignment.
* *Witness length.* `InNP` gives `∃ w, |w| ≤ B x`, and `V` is not padding-invariant, so no single
  exact-length encoding works. The family is a selector-guarded disjunction `orCNF` of the
  exact-length encodings for `ℓ = 0, …, B x`. Each disjunct pins the same `x`, and
  `orCNF_sat_iff : SAT (orCNF ds) ↔ ∃ C ∈ ds, SAT C` makes the disjunction exact.

Key lemmas: `sat_shiftCNF`, `orCNF_sat_iff`, `exactWitnessCNF_sat_iff`,
`witness_iff_SAT_witnessLenCNF`, and the length bounds `exactWitnessCNF_length_le`,
`tseitinNet_length_le`.

**The Karp-reduction obligation is isolated, not assumed.** The module defines `PolyTimeWord`
(a `Machine 1` computing a word in polynomial time via `Tape.content`), `CNFMapPolyTime`,
`CNFPolySize`, `KarpReductionCNF` and `CookLevinObligation`, and proves

```
cookLevin_net_karp_conditional (L) (h : InNP L) :
    ∃ cnf, (∀ x, L x ↔ SAT (cnf x)) ∧ (CookLevinObligation cnf → KarpReductionCNF L)
```

The equivalence is unconditional; the obligation is an ordinary hypothesis.

**Remaining.**

1. `CNFPolySize` for this family: a polynomial bound on the total gate-list length of `tapeNetlist2`
   **including `Gate.inp` leaves**. `tapeNetlist2_numGates_poly` bounds `numGates`, which does not
   count input leaves. The missing lemma is a leaf-count bound (structurally polynomial: the read
   gadgets emit `O(n1+n2)` input nodes and there are polynomially many steps), after which the
   factor `B x + 1` from the disjunction has to be absorbed.
2. `CNFMapPolyTime`: a `Machine 1` serialiser for the netlist plus the selector layer, with a
   polynomial step bound.

Discharging both turns the conditional into `KarpReductionCNF L`.

The formula-based `MachineToCircuit` in `CookLevin.lean` remains a separate open gap and is not
needed on this route: a `Netlist` is a DAG with shared subcircuits, which is why the netlist
statement is the one that closes.

## Clean-run composition and the reset gap

`PVNP/CleanRun.lean` (836 lines) and `PVNP/MCSPLocalClean.lean` (100 lines) address the finding that
`PolyTime2` is not closed under `&&`.

**Design.** `CleanRun M len f` says `M` computes `f` within a polynomial bound, *first* halts at some
`t`, and at that moment the work tape is blank and every head is at 0. The first-halt conjunct is
essential: it pins the handoff to the moment the tape is known clean.

**The sequencer.** `seqM M1 M2` has `Q = M1.Q + 2*M2.Q`: it runs `M1`; at `M1`'s halting state it
hands off to one of two copies of `M2` selected by `M1`'s verdict bit. Both copies halt at the same
horizon, but only the accepting copy can accept, which makes the composite absorbing. Proved:
`seqM_absorbing`, the simulation stack (`Sim1`, `Sim2`, `sim1_start/step/handoff`, `sim2_step`,
`sim1_run`, `sim2_run`), the run specification (`seqM_run_final`, `_halt`, `_accept`, `_first`,
`_clean`), and the key closure

```
CleanRun.comp : CleanRun M1 len f → CleanRun M2 len g →
    CleanRun (seqM M1 M2) len (fun a => f a && g a)
```

with horizon `t1 + 1 + t2` and packaged bound `(c1+c2+1)*(len args+1)^(max deg1 deg2)`. Also
`CleanRun.toPolyTimeK`, `CleanRun.mono`, `CleanRun.lift12`, and a concrete non-vacuous instance
`acceptNowM` (constant `true` at horizon 0).

**Consequence for MCSP.** `MCSPLocalVerifierPolyTime_and_of_clean`:
`LenOKClean Mlen → RestOKClean Mrest → PolyTime2 (fun x w => lenOK x && restOK x w)`, and the
`MCSPLocalVerifierPolyTime` version. Still conditional on the two engine machines.

**Honest limits.** `CleanRun` is deliberately strong — syntactically blank work tape, heads at 0 — so
existing scanners such as `ttNonemptyM` do not satisfy it; giving them a counter/rewind discipline is
future work. A `reset` *direction* is not expressible in this model, because a machine cannot detect
the left end of the work tape; the reset obligation therefore sits on the component machines. The
composition itself is unconditional.

## The lenOK machine: phases and one halving sweep

`PVNP/MCSPLenOK.lean` (862 lines) builds `lenOKM : Machine 2` (40 states) implementing the planned
algorithm: scan the first unary prefix into `n` driver pairs, skip the second prefix, count the
truth table as `u` value pairs, then sweep-halve the value counter once per driver.

Proved: `lenOKM_absorbing`; the phase computation `phases_run` (after `phaseTotal x` steps the work
tape is `sentinelCells ++ driverCells n ++ sepCells ++ driverCells u`); and the abstract halving sweep
`sweep_run`: from `seD0S0` on `zipper l (flatPs ps)` with `SweepOK d0s0 ps`, after `2*|ps|+2` steps
the state is `blankSt (foldPs d0s0 ps).1` and the tape is the folded zipper. Supporting definitions
include the machine modes, `pairTrans`, `P`, `stepCfg_lenOK`, the zipper and fold operations,
`SweepOK`, and the driver-cell and work-tape lemmas.

Footprints: `init_run` is `[propext]`; the phase and sweep lemmas `[propext, Quot.sound]`;
`lenOKM_absorbing` adds `Classical.choice`.

**The round arithmetic is proved.** The abstract, machine-independent core is done:
`foldPs_region_active` (one sweep folds the status region to `halveK`/`halveD` by parity and maps
`(ds, vs)` to `(consumeDriver ds, (halveAux true vs).2)`), `foldPs_region_empty`, `foldPs_fin0`,
`accept_blankSt_finMode` (accept iff the count is `1`), `halveAux_count_even`, and
`halveIter_count : countTrue vs = 2^k * countTrue (halveIter k vs)`. So after `k` sweeps each
finishing keep, the value count has been divided by `2^k`; rejection on an odd value and acceptance
exactly when `u = 2^n` follow.

**Two corrections to the rewind specification**, found by hand-tracing the transition table: the step
count is `2S + 3`, not `2S + 2` (the `rw0` state takes one extra left move before the first pair is
read), and the resulting tape carries a trailing blank, so the conclusion needs an all-false pad
relation — `zipper [true,false] (flatPs (regionPairs n u) ++ pad')` with `pad'` all false — rather
than the exact listing. `sweep_run` needs the same pad generalisation.

**Remaining.** (1) the rewind with the pad relation; (2) the `n`-round machine composition;
(3) the final `LenOKPolyTime2` with horizon `phaseTotal + O((n+u+2)²) ≤ 100*(|x|+|w|+1)²`.

## perm ∈ VNP: two premise bugs, and the summation identity

`PVNP/PermVNP.lean` (1169 lines) and a revision of `PVNP/ArithCircuit.lean` (881 lines). The agent
found two genuine bugs in the premise, either of which made the target statement false.

**Bug 1 — the family was not the permanent.** `sumFunctions` did not enumerate all functions
`Fin n → Fin n`. Its `extendFun` mapped the first `n` coordinates into `Fin n` while recursing on
`n`, so it produced only functions with `τ(0) = 0`; for `n = 2` it enumerated 2 of the 4 functions,
and `perm 2` missed the term `x₀₁x₁₀`. It is replaced by `sumFunRect` / `sumFunctions`, and `perm`
is now the true permanent.

**Bug 2 — the VNP coordinate convention.** `InVNP`'s `combine` hard-coded the input block as the
first `n` coordinates. With `perm`'s `n*n` variables, the VNP sum would then be independent of input
coordinates `n, …, n*n−1`, while the permanent is not, so `perm ∈ VNP` was provably false under that
definition. `InVNP` now carries an input-variable count `N n` and `combine` takes it;
`VP_subset_VNP` was updated accordingly. A `Field` class (extending the project's `CommSemiring` with
`neg`, `sub`, `inv`) and `nCast` were added.

**Proved.** `permVerifier_combine`; `permPhi_matOfFun` (on a one-hot matrix, `permPhi` equals
`if IsPerm f then prodRows σ f else 0`); and the main identity

```
witnessSum_permVerifier :
  witnessSum (n*n) (fun e => permVerifier n (combine (n*n) σ e)) = perm n σ
```

under `hchar : ∀ k, 2 ≤ k → k ≤ n → nCast k ≠ 0`. The supporting row-by-row Boolean summation core
(`witnessSum_split`, `witnessSum_rowDeltas`, `decode_join`, …) is also proved. `indicatorCircuit` is
defined, and `eval_indicatorCircuit` proves `(indicatorCircuit n).eval σ = permIndicator n σ`.

**Now proved.** `permIndicator_in_VP` with exponent `k = 100`; `permVerifier_in_VP` by `InVP.mul`;
and `perm_in_VNP (hchar) : InVNP (perm)`, packaged with `N n = r n = n*n`. The bounds are proved
constructor-by-constructor rather than by unfolding the whole circuit — row and column sums
`(n+2)^2`, `linSubCircuit` `(n+2)^6`, `deltaCircuit` `(n+2)^14`, the delta products and eps block
`(n+2)^20`, `indicatorCircuit` `(n+2)^100` — which is what avoids the `omega`/`whnf` blowup.
Footprints: `permIndicator_in_VP` and `permVerifier_in_VP` are `[propext, Quot.sound]`; `perm_in_VNP`
adds `Classical.choice`.

**Characteristic condition.** `hchar` holds exactly when the characteristic is 0 or greater than `n`;
a uniform `InVNP` statement over one field needs characteristic 0. Over `F₂` with `n ≥ 3` it genuinely
fails: `2 = 0`, so `(n−1)! = 2! = 0`, and `delta` cannot separate row sums `1` and `3`, which are the
same element.

This is another self-correction of the first order: the earlier definitions were not merely
incomplete, they made the target statement false.

## Red-team audit: `CleanRun` is effectively uninhabited

An adversarial vacuity audit of the new modules found one serious problem, and confirmed the rest.

**The defect.** `Tape` is a zipper: `moveR` sets `left := cell :: left` and `right := right.tail`,
and `moveL` is dual. Hence `left.length + right.length` never decreases — it is preserved when moving
into existing cells and increases by one when moving off an end. `Tape.blank` has
`left = right = []`, so **after any work-head move it is unreachable**. Since
`CleanCfg c := c.work = Tape.blank ∧ heads at 0`, only machines that never move their work head can
satisfy it.

The composition itself is sound. The audit checked `seqStep_handoff` (control enters exactly one
block), `seqAccept_inr` (the false copy cannot accept), and `seqM_run_first` (first halt at
`t1 + 1 + t2`); the two `M2` copies cannot interact because control is single and the handoff bit is
fixed. But the *use* is vacuous: `MCSPLenOK` ends with a non-blank tape, `ttNonemptyM` leaves heads
forward, so no `LenOKClean` or `RestOKClean` witness exists, and `MCSPLocalVerifierPolyTime_of_clean`
rests on an empty hypothesis.

This is the failure mode of [note 23](23-model-degeneracy.md) **inverted**: the conditional is true
because its hypothesis is uninhabited, not because its conclusion is empty.

**The fix.** Redefine cleanliness semantically: the work tape is clean when every cell is `false` (the
zipper structure is irrelevant — any all-false tape behaves extensionally like a blank one), and all
input heads are at 0. Prove the tape-equivalence lemma ("any two all-false tapes are indistinguishable
to any machine") and re-derive `CleanRun.comp` and the MCSP reassembly under the semantic notion.
Until that lands, the `MCSPLocalClean` conditional is vacuous and should be read that way.

**The rest of the audit.**

* `InVNP` — sound. `InVP` is inhabited; `combine` overwrites only `[N, N+r)` and falls back to `x i`
  (that fallback is exactly why `VP ⊆ VNP` works); a huge `N` cannot shoehorn an arbitrary family,
  because the identity forces `f = 2^r · g` with `g ∈ VP`.
* `CookLevinLang` — sound equivalence. The selector gadget pins correctly (`orCNF_sat_iff`), `padCNF`
  pins `x`, and `witness_iff_SAT_witnessLenCNF` is real. It is not yet a Karp reduction:
  `CNFPolySize` and `CNFMapPolyTime` are honestly named obligations, and the family may be
  exponentially large.
* `TseitinNet` — sound. `tseitinNet_sat` is stated at the fixed assignment `netAssign N σ`, not
  existentially, so a model cannot ignore the inputs; `pinnedCNF_sat_iff` recovers agreement with `σ`.
* `MCSPLenOK` — sound as far as it goes, but it proves no `lenOK_polyTime2`; the headline is a
  `def : Prop`, and the phase machine is non-clean, so it cannot feed `LenOKClean`.
* `Resolution.dpll_split_lemma` — sound and the intended existential form; it does not give a
  size-preserving extraction, which the file already says.
* `JKStatement`/`RWStatement` — `def`s with free `Prop` fields; they assert nothing.

## restOK: parse, two machines, and the exact split

`PVNP/RestOKParse.lean` (809 lines) lifts the MCSP local verifier from a Boolean relation to machines.

**The parse.** On the encoded witness `encNat L ++ encC C ++ table`, the lemmas `takeUnary_encWitness`
and `parseC_encWitness` recover the header and the circuit, and `restOK_encWitness` identifies
`restOK` with the three checks `numGates ≤ s`, `inputsLt`, and `localCheck`. The general decomposition
is `restOK_eq_of_parse`; on the honest witness, `restOK_localWitness_true` is completeness and
`restOK_localWitness_sound` is soundness (acceptance implies the gate bound, the input range, and
that `C` computes `tt`).

**Two machines.** `unaryLeM` decides `(takeUnary w).1 ≤ (takeUnary x).1` by a lockstep scan, with
`unaryLe_polyTime2` — this is the arithmetic core of `numGates ≤ s`. `hdrCountM` consumes the leading
header in `L+1` steps, leaving `replicate L true` on the work tape; it is a bare phase, not yet a
clean-run stage.

**The exact split.** `restOK_eq_gate_and_local : restOK x w = restOKGateFn x w && restOKLocalFn x w`,
with clean-run interfaces `RestOKGateClean` and `RestOKLocalClean`, and

```
RestOKClean_of_parts : RestOKGateClean Mg → RestOKLocalClean Ml → RestOKClean (seqM Mg Ml)
MCSPLocalCorePolyTime_of_parts : ...
```

**The local-check invariant, stated exactly.** `localIterOK n gs table a j` is the single read-and-compare
at table position `a*M + j`; `outOK` is the output equation; and

```
localCheck_eq_forall : localCheck n gs table tt = true ↔
  ∀ a < 2^n, (∀ j < gs.length, localIterOK n gs table a j = true) ∧ outOK n gs table tt a = true
```

A local-check machine must maintain exactly this over unary `(a,j)` counters.

**Remaining.** The stack-based parser machine, the local-check machine, and rewind/erase wrappers for
`hdrCountM` and `unaryLeM`.

**Caveat, now resolved.** `RestOKClean_of_parts` composes through `CleanRun`, which the red-team
audit found effectively uninhabited — `CleanCfg` demanded a syntactically blank tape, unreachable
after any work-head move. The semantic fix has landed (next section), so the packaging is no longer
vacuous. The parse lemmas, `unaryLe_polyTime2`, the header phase, and `localCheck_eq_forall` were
never affected.


## Cleaning `CleanRun`: semantic blankness instead of syntactic

The red-team audit was right: `Tape` is a zipper that only grows (`moveR` conses onto `left`,
`moveL` conses onto `right`), so `left.length + right.length` never decreases and `c.work = Tape.blank`
is unreachable after any work-head move. Every `CleanRun` obligation was therefore vacuous. The fix
replaces the definition, not the obligation:

* `Tape.AllFalse t` — head cell `false` and every cell of both sides `false`;
* `Tape.Agree t1 t2` — the same tape in a different zipper shape (head cell and every offset value equal);
* `run_agree` — a machine cannot distinguish `Agree` work tapes: same state and input tapes at every
  time, with `Agree` preserved (`agree_stepTape`, `stepCfg_agree`);
* `run_agree_blank_of_allFalse` — a run from any all-false tape has the same state as the run from
  `Tape.blank`;
* `CleanCfg c := Tape.AllFalse c.work ∧ ∀ i, (c.inputs i).pos = 0`.

`moved_blank_ne_blank` records the old obstruction, and `moved_blank_allFalse` shows the same moved
tape is semantically blank. Non-vacuity is a theorem: `moveCleanM` writes `false` and moves right,
and `moveCleanM_cleanRun : CleanRun moveCleanM (fun _ => 0) (fun _ => true)` is a moved-head clean
run. `CleanCfg.of_blank` keeps exact blankness as a special case.

The composition is re-derived through the agreement simulation (`Sim2` weakened to `Tape.Agree`,
`sim1_handoff` producing an all-false handoff, `seqM_base2` bridging to `Tape.blank`), with
`CleanRun.comp` and `CleanRun.comp_polyTimeK` unchanged in statement. 1164 lines, main build 76 jobs,
footprints `[propext]` / `[propext, Quot.sound]`, no `sorryAx`.

One part of `CleanRun` is not addressed by the work-tape fix: the handoff starts `M2` at
`startCfg` with every head at `0`, so a component must *end* with its input heads rewound. A plain
left-to-right scanner cannot do that without a counting/rewind phase, which remains future work and
is intrinsic to the sequencer, not an artefact of the tape representation.

## The gate-list length and CNF size bounds

`PVNP/CNFBound.lean` (680 lines) closes the polynomial-size half of the netlist Cook–Levin reduction.

**Gate lists, leaves included.** `gatesLength N := N.gates.length` counts input leaves as well as
gates. `Expr.emitEnv_gateCount` shows `(emitEnv env k).1.length = e.gateCount` with
`gateCount = weight + inpCount`, `inpCount ≤ (N+1)*(weight+1)`, hence `gateCount ≤ (N+2)*(weight+1)`.
Layer induction gives the exact `buildLayers2` length, `regCount2 + T*layerGateCount + acceptGateCount`,
and therefore

```
tapeNetlist2_gatesLength_poly :
  ∃ a d, 1 ≤ d ∧ ∀ n1 n2,
    gatesLength (tapeNetlist2 M (c*(n1+n2+1)^deg) n1 n2) ≤ a*(n1+n2+1)^d
```

with `a = 5e6 * (27*(M.Q+c+2))^6` and `d = 6*max deg 1 + 1`.

**CNF size.** `orCNF_length_le` and the disjunct bound `3*a*(|x|+ℓ+1)^d + 1 + |x|` feed the arithmetic
in `witnessLenCNF_polySize`:

```
CNFPolySize (witnessLenCNF M cT degT (witnessBound cW degW))
```
with exponent `max degW 1 + (6*max degT 1 + 1)*max degW 1`, and `verifierCNF_polySize` follows.

**The capstone, strengthened.** `cookLevin_net_karp_conditional_polySize` now yields, for `L ∈ NP`,
a `cnf` with the equivalence and `CNFPolySize` *unconditional*; only `CNFMapPolyTime` (building the
serialising `Machine 1`) is still open:

```
∃ cnf, (∀ x, L x ↔ SAT (cnf x)) ∧ CNFPolySize cnf ∧ (CNFMapPolyTime cnf → KarpReductionCNF L)
```

Footprints: `[propext]` for `emitEnv_gateCount`, `[propext, Quot.sound]` for the bounds,
`[propext, Classical.choice, Quot.sound]` for the capstone. No `sorryAx`.


## CNF serialisation and the emitter machine

`PVNP/CNFSerial.lean` (588 lines) builds the machine side of the CNF map on a test family.

**Encoding.** A prefix-free two-bit-tag layout, no Mathlib: formula `11 clause* 00`, clause
`10 literal* 00`, literal `01 polarity (1^var 0)`. `encCNF` writes it and a total decoder
`decCNF` (malformed input → `[]`) reads it, with the roundtrip

```
decCNF_encCNF : ∀ C, decCNF (encCNF C) = C
```

proved by strong induction on the remaining length (`parseLit_snd_length_lt` and friends).

**The machine.** `emitMachine : Machine 1` (12 states, absorbing) streams the input and emits, per
input bit, the 8-bit block of the unit clause `[[⟨0,b⟩]]`, serialising `unitBitCNF x`. `run_emit_aux`
gives the exact run of `8·|rest| + 2` steps from the block loop, and

```
emitMachine_run : (run emitMachine (8|x|+4) (startCfg ...)).state = halt ∧
                  Tape.content ... = encCNF (unitBitCNF x)
```

so `polyTimeWord_unitBitCNF` (deg 1, c = 10) and `cnfMapPolyTime_unitBitCNF : CNFMapPolyTime
unitBitCNF`. The emitted word genuinely depends on `x`; this is a real serialiser, not a fixed
netlist.

**The general gap, named.** `EmitsWitnessLenCNF M cT degT B := PolyTimeWord (fun x => encCNF
(witnessLenCNF M cT degT B x))`, and `cnfMapPolyTime_of_emits` shows that obligation is exactly
sufficient for `CNFMapPolyTime (witnessLenCNF …)`. Three pieces are not built: a machine-level
compiler emitting the gate list of `tapeNetlist2`, a counter enumerating `ℓ = 0 … B x` while the
work tape is also the output, and the `orCNF` selector layer with the `pinInputs` block. The `unitBitCNF`
family needs none of these, which is why it closes.

Footprints: `[propext, Quot.sound]` for the roundtrip and run lemmas, `[propext]` for the
conditional `cnfMapPolyTime_of_emits`. No `sorryAx`. Main build: 78 jobs.


## The local-check machine: toolkit delivered, composite honestly open

`PVNP/LocalCheckMachine.lean` (496 lines) does not prove `RestOKLocalClean`. It delivers the phase
toolkit with exact run lemmas, which is the right granularity for this composite.

**Random-access seek.** `seekM_run`: from a work tape `⟨L, true, replicate k true ++ false :: R⟩`,
after `k+2` steps the head halts on the terminating `false` with the run preserved to the left and
the input tapes untouched (`seekM_inputs`). This is the primitive a counter needs to walk to a
computed offset.

**Atomic comparator.** `eqCleanM` accepts exactly when the first bits of its two input tapes agree,
in one step, heads never moving, work tape blank — so it is a genuine

```
eqCleanM_cleanRun : CleanRun eqCleanM len2 (fun a => decide (bitOf (a 0) 0 = bitOf (a 1) 0))
```

and it bridges to the specification: `eqCleanM_decides_localIterOK` (given the staged bits are the
stored table value at `a*M+j` and the gate equation) and `eqCleanM_decides_outOK`.

**Erase/rewind.** `clearM_run` overwrites a unary run with `false` in `k+2` steps; `clearM_allFalse`
and `clearM_cleanCfg` turn that into a full clean handoff when the surrounding tape and the input
heads are already clean.

**The residual, named.** `LocalCheckMachineExists : Prop := ∃ Ml : Machine 2, RestOKLocalClean Ml`,
with `localCheckMachineExists_iff` unfolding it. No axiom, no `sorry`; it is a statement.

**What is missing, precisely.** (1) the witness decoder recovering `(n,s,tt)` and `(L,C,table)`;
(2) unary multiplication building `a*M+j` (`seekM` advances across a run, it does not multiply);
(3) the gate evaluator over `valBlock … .take j` and `assignOf n a` with counted child lookups;
(4) the two nested loops `a < 2^n`, `j < M` with the per-block `outOK`; (5) global two-directional
cleanup. The file states this list and claims none of it. Main build: 80 jobs; footprints
`[propext]` / `[propext, Quot.sound]`.


## The gate stage: counter, rewinder, and a complete unary comparator

`PVNP/GateMachine.lean` (893 lines) does not prove `RestOKGateClean` — the prefix-code parser is still
missing — but it proves the gate bound's engine outright and the machine toolkit around it.

**Cleanliness by discipline.** `WritesOnlyFalse M` (every transition writes `false`) is preserved:
`allFalse_run_of_writesOnlyFalse` shows an all-false work tape stays all-false at every horizon. This
is the cheap way to keep `CleanCfg`'s work half without tracking tape contents cell by cell.

**Bounded counter.** `counterMachine k wdir idirs` (`Q = k+1`, state value = steps done) moves the
work head `wdir` and the input heads `idirs` for exactly `k` steps, writes only `false`, is absorbing,
and `counterMachine_first` proves first halt at `k`. Instances `moveLeftM k`, `eraseM k`,
`rewindEraseM k`. `rewindEraseM_cleanCfg`: from input heads at positions `≤ k` and an all-false work
tape, after exactly `k` steps the heads are at `0`, the work tape is all-false, and the control is the
halt state — the linear rewind that `CleanRun` demands.

**The unary comparator is a genuine clean run.**

```
unaryCmpM_cleanRun :
  CleanRun unaryCmpM len2 (fun a => decide ((takeUnary (a 1)).1 ≤ (takeUnary (a 0)).1))
```

It scans both unary runs in lockstep (recording a `true` per cell to find the left end), rewinds,
erases, and ends clean; horizon `2·min+2`, first halt at that horizon. On unary blocks the acceptance
is exactly the gate-budget test:

```
unaryCmpM_accept_encNat : unaryCmpM.accept (run … ) = decide (s ≤ g)
```

so `unaryCmpM_polyTime2 : PolyTime2 (fun x w => decide ((takeUnary w).1 ≤ (takeUnary x).1))`.

**Interface.** `restOKGateFn_honest_true_iff` restates the gate stage on the honest witness as
`C.numGates ≤ s ∧ inputsLt n C`, and `RestOKGateClean.toPolyTime2` records that any future
`RestOKGateClean M` yields `PolyTime2 restOKGateFn` — the remaining input to
`MCSPLocalCorePolyTime_of_parts`.

**What remains for `RestOKGateClean`.** Decode `x = encInst n s tt`; rewind/erase after `hdrCountM`;
parse `C` from the next `L+1` bits — a pushdown store on the single work tape, the hard part, not
attempted; transplant the unary comparison to the work-tape block; fold `inputsLt n C`; finish with
`rewindEraseM`. Steps 1–2 and 4–6 are covered by components in this file.

Main build: 82 jobs; footprints `[propext]` / `[propext, Quot.sound]` (`Classical.choice` only on
`restOKGateFn_honest_true_iff`, inherited from `restOKFn_localWitness`). No `sorryAx`.

## The local stage: doubling, a constructor-level evaluator, and the loop invariant

`PVNP/LocalGateMachine.lean` (405 lines) adds the arithmetic and gate-evaluation pieces on top of the
seek/compare/erase toolkit.

**Doubling, exact.** `doubleM_run`: after `3·|x|+1` steps the machine halts with
`2·|x|` `true`s on the work tape — a unary word of length `n` becomes one of length `2n`, with
`doubleM_inv` giving the boundary invariant at every prefix. General numerals are not proved;
`UnaryMulNumeralExists` states the `∀ k` obligation as a `Prop`, and `UnaryOffsetExists` states the
`a*M+j` obligation — both open, neither an axiom.

**Single-gate evaluator, exact and oracle-free.** `evalGateM` reads a gate code `encG g ++ pre` on
tape 0 and the staged operand bits on tape 1, classifies `g` by its prefix, and writes
`Gate.eval vals σ g` to the work cell. Per-constructor exact lemmas for `inp`, `const`, `not`, `and`,
`or`, assembled in `evalGateM_correct`. It does not parse the unary child indices; the child values
must already be staged, which is the boundary the file states.

**The loop invariant, named and bridged.**
`LocalCheckInvariant n gs table tt` is exactly the right-hand side of `localCheck_eq_forall` —
`localIterOK` at every gate of every block plus `outOK` at block end — and

```
localCheckInvariant_iff_localCheck : LocalCheckInvariant n gs table tt ↔ localCheck n gs table tt = true
```

so a loop machine establishing it computes `localCheck`. No loop machine is built or claimed.

**Remaining.** General `k` and the offset `a*M+j`; the nested loops `a < 2^n`, `j < M` driving
offset/seek/evaluator/comparator; the witness decoder and global two-directional cleanup from the
baseline file's list. Main build: 84 jobs; footprints `[propext]` / `[propext, Quot.sound]`, no
`sorryAx`.

## The parser round: stack, tokens, and the agreement theorem

`PVNP/GateParse.lean` (693 lines) reduces the gate stage to a single named machine obligation.

**A tape stack.** `StackOp` (`push b`, `pop`, `peek`) with `stackM op : Machine 2`; the stack is the
cells strictly left of the work head, the head cell is scratch. Exact one- and two-step run lemmas
`stackM_push_run`, `stackM_pop_run`, `stackM_peek_run`, with `stackM_absorbing`.

**Tokenisation.** `UCTok` (`inp i`, `not`, `and`, `or`), `tokArity`, `tokBits`, `encTokList`, and

```
encC_eq_encToks      : encC C = encToks (encTokList C)
numGates_eq_countGate : C.numGates = countGate (encTokList C)
inputsLt_eq_allInpOK : inputsLt n C = allInpOK n (encTokList C)
```

**The agreement theorem.** An arity stack `consume`/`pushArity`/`stepTok`/`runToks` consumes a term
exactly as recursive descent does: `runToks_encTokList` (one slot consumed, no zero left) and
`runToks_encTokList_nil`. The token descent `parseToks` agrees with the bit parser:

```
parseC_parseToks_agree :
  parseC ((encC C).length + 1) (encC C) = some (C, []) ∧
  parseToks ((encTokList C).length + 1) (encTokList C) = some (C, [])
```

**The reduction.** `gateTokenFn` computes the gate stage through the token folds, and
`gateTokenFn_eq : gateTokenFn x w = restOKGateFn x w` for all inputs. The residual is the named

```
GateTokenScanClean M := CleanRun M len2 (fun a => gateTokenFn (a 0) (a 1))
GateTokenScanEngine  := ∃ M, GateTokenScanClean M
RestOKGateClean_of_engine : GateTokenScanEngine → ∃ Mg, RestOKGateClean Mg
```

**What remains.** The monolithic scan machine: decode the instance, consume unary `L`, tokenise the
`L+1`-bit circuit block, drive the arity stack, accumulate `countGate` and `allInpOK`, rewind with
`rewindEraseM`. A concrete technical gap is that the tape stack stores one bit per cell, so the arity
values 0/1/2 need a two-cell tag or unary slot encoding. Every sub-obligation around it is proved.

Main build: 86 jobs; footprints `[propext]` / `[propext, Quot.sound]`, no `sorryAx`.

## The multiplier round: general k, the increment, and the `+j` append

`PVNP/LocalMulMachine.lean` (446 lines).

**Fixed-numeral multiplication, all `k`.** `mulNumeralM k : Machine 2` (`Q = k+2`) reads tape 0 once
and writes `k` trues per input symbol, with

```
mulNumeralM_run : (run (mulNumeralM k) ((k+1)*|x|+1) …).state = halt ∧
                  … .work = ⟨replicate (k*|x|) true, false, []⟩
mulNumeralM_inv : every symbol boundary, state R, head at t, k*t trues
```

supporting `mE_chain` (the downward emission chain `E_j →(k−j) E_k`), `mulNumeralM_symbol_pos`
(one symbol in `k+1` steps), and `mulNumeralM_two` re-deriving the baseline `doubleM` as `k=2`.

**Block increment.** `incrM_step`: one step appends a `true` to a unary run when the head sits on the
blank past it — the `a ↦ a+1` primitive for the outer loop.

**The `+j` append.** `emitTape1M_run`: reading tape 1 emits one `true` per symbol onto the work tape,
appending unary `|y|` to the block left of the head, in `|y|+1` steps.

**Precisely what is not built.** The variable-multiplier product `a*M` is stated as the `Prop`
`UnaryMulVariableExists` (needs a nested re-scan of a variable-length run); the `2^n` outer bound as
`PowBoundExists`; together they are `UnaryOffsetFullExists`. Fixed `M` is complete: product plus
append gives `a·M + j`. The nested local-check loops and `RestOKLocalClean` reassembly are unchanged
from the baseline gap list.

Main build: 88 jobs; footprints `[propext]` / `[propext, Quot.sound]`, no `sorryAx`.

**Honest null result on the variable product.** A follow-up round attempted both Props and closed
neither. The concrete obstacle is now recorded in the file: the model's input tapes are read-only
(`InTape` carries only `data` and `pos`), so tape 1 cannot serve as scratch and the single writable
work tape must shuttle. The attempted counted-rewind machine (`rewStep`/`rewindM`, per-state
transitions clean, `rwS_succ_step`/`rwS1_succ_step` proved) did not converge on the whole-run lemma:
closing the `Config` equality needed a `funext` plus truncated-subtraction argument on the input
vector that `simp` either skipped or closed prematurely. The unfinished file was withdrawn, the
baseline restored, and the design written into the gap note. This was an engineering failure in one
round, not an impossibility claim. **Update:** `UnaryMulVariableExists` has since been proved — see
[note 31](31-variable-product.md) — and the meaningful power statement in
[note 35](35-power-emitter.md); `PowBoundExists` itself is vacuous as stated.

## The token-scan skeleton: one bit per slot

`PVNP/GateScan.lean` (1086 lines) resolves the arity-encoding blocker and builds the scan machine's
core.

**One bit per slot suffices.** `runToks`' stack only ever holds `1` and `2` (`pushArity` pushes
those; `consume` maps `2 ↦ 1` or pops a `1`), so `1 ↦ false`, `2 ↦ true` is a faithful encoding:
`consume_bits`, `pushArity_bits`, `StackOk_consume`, `StackOk_pushArity`, `runToks_stackOk`,
`sum_stepTok`. The slot count is exactly the nonnegative counter `runPend` (`p ↦ p − 1 + arity`,
`none` at `p = 0`), and

```
runToks_eq_runPend : runToks ts s = runPend ts (sumStack s)
runPend_one_iff   : runPend ts 1 = some 0 ↔ runToks ts [1] = some []
```

**The scan machine.** `scanM : Machine 2` (15 states) reads one staged token per cell (tape 0: arity
nonzero, tape 1: arity two) and drives the slot counter. Exact phases: `scanM_start_one`
(initialise to one slot), `scanM_token` (read / decrement / check / increment, returning to the read
state with counter `p − 1 + tokArityB b0 b1` in `3/4/5` steps), `scanM_underflow` (arity-zero
underflow rejects in three steps), `scanM_end` (accepts iff the counter is zero).

**The iteration, proved.** `ScanMachineVerdict` is now a theorem: accept after `Σ tokStepsB + 1 + 3`
steps equals `decide (runPend ts 1 = some 0)`. The proof is `scanM_verdict_gen`, an induction on the
remaining token list maintaining state, head offset, counter `runPend rest p`, and the two staging
hypotheses (`m0[k+j]?`, `m1[k+j]?` carry the token bits), with underflow covered on all three token
paths (`scanM_underflow`, `scanM_underflow1`, `scanM_underflow2`). Composing with `runPend_one_iff`
gives the machine-level agreement

```
scanM_verdict_eq_runToks : accept = decide (runToks ts [1] = some [])
```

which is the counterpart of `parseC_parseToks_agree`.

**Honest deviation.** Tokens are staged on the input tapes, not a work-tape region: a single work head
cannot read a token region while the stack grows toward it. Recorded in the file. The full engine
(`GateTokenScanEngine`) still needs the decoder, the block staging, and the `countGate`/`allInpOK`
folds.

Main build: 90 jobs; footprints `[propext]` / `[propext, Quot.sound]`, no `sorryAx`.

## The instance decoder

`PVNP/GateDecode.lean` (346 lines): `instDecodeM : Machine 2` reads the instance from tape 0 and
stages the two unary fields on the work tape. Exact run:

```
instDecode_run : after n + s + 2 steps, state 2,
  work = ⟨replicate s true ++ false :: replicate n true, false, []⟩,
  inputs 0 = ⟨encInst n s tt, n + s + 2⟩,  inputs 1 = ⟨w, 0⟩
```

so the head sits at the start of `tt` and tape 1 is untouched. `instDecode_layout_decInst` ties the
staged run lengths to the values `decInst` returns.

**The staging blocker, recorded.** `scanM` reads its masks from the input tapes, which are read-only;
a machine cannot write `arityNZ`/`arityTwo` there. The composite therefore needs a scan that reads
the tag bits directly from the witness tape (allowed — reading is fine) with the arity stack on the
work tape, and the `inp` case must skip its unary index. That is the honest next architecture; no
staging theorem is claimed.

## The tag-reading scan: reading the witness directly

`PVNP/GateTag.lean` (1178 lines) removes the mask-staging step entirely: `scanTagM : Machine 2`
(17 states) reads tag bits from tape 1 (reading is allowed; the tape is read-only) and keeps the
arity stack as `replicate p true` left of the work head. Decrement is `moveL` with the exposed cell
revealing underflow; push is `write true`, `moveR`.

**Every token cycle is exact.** `scanTagM_inp` (`i+4` steps, consumes the unary index, counter
`p−1`), `scanTagM_not` (5 steps, counter `p`), `scanTagM_and` (7, `p+1`), `scanTagM_or` (7, `p+1`),
unified by

```
scanTagM_token : from the read state with the input head at pre ++ tokBits t ++ suf and stack p,
  after tagSteps t the machine is back in the read state, the head has advanced by |tokBits t|,
  and the stack is p - 1 + tokArity t
```

**The iteration, proved.** `TagScanVerdict` is a theorem: from `⟨encToks ts, 0⟩` on tape 1 with a
one-slot stack, accept after `tagSum ts + 3` steps equals `decide (runPend ts 1 = some 0)`, by
`scanTagM_verdict_gen` (induction; positive case via `scanTagM_token`, `p = 0` via the unified
underflow `scanTagM_underflow_token` plus `Absorbing.accept_stable`, empty case via `scanTagM_end`).
Composing with `runPend_one_iff`:

```
scanTagM_verdict_eq_runToks : accept = decide (runToks ts [1] = some [])
```

so the tag-reading architecture is verified from one token through the whole-list verdict.

**Remaining.** The `countGate`/`allInpOK` accumulation (the `inp` cycle consumes but does not check
the index); the clean-run composition and `RestOKGateClean`. Main build: 94 jobs.

## The gate-count pass

`PVNP/GateCount.lean` (517 lines): `countGateM : Machine 2` reads the tag bits from tape 1 and emits
one `true` per gate token, extending the same work run as the stack. Per-token cycles exact:
`countGateM_inp` (`i+2` steps, no emission), `countGateM_not` (2, emit), `countGateM_and` /
`countGateM_or` (3, emit), unified in `countGateM_token` with `countSteps t = |tokBits t|` and
emission `if tokIsGate t then 1 else 0`. The list run `countGateM_run` carries the counter
`p + countGate rest`, and

```
countGateM_run_start : after |encToks ts| + 1 steps, halted accepting,
  tape 1 head at |encToks ts|, work.left = replicate (countGate ts) true
```

with `countLen_eq_encToks` identifying the step count with the token-region length.

**Remaining.** `allInpOK` (the `inp` cycle consumes but does not check the index); comparing the
emitted count to `s`; the clean-run composition. Main build: 96 jobs; no `sorryAx`.

## The `allInpOK` core: rewind and lockstep comparison

`PVNP/GateInp.lean` (697 lines).

**Saturating left rewind.** `rewindInM k = counterMachine k Dir.N (fun j => if j = 0 then Dir.L else Dir.N)`
moves input 0 left `k` steps with position `pos - k` (Nat subtraction, i.e. saturating at 0), input 1
fixed, halting at `k`; `rewindInM_to_zero` resets a head whose position is `≤ k`.

**Lockstep comparator.** `cmpLockM` advances tape 0 (the unary `n` block at position 0) and tape 1
(the unary index of an `inp` token) together while both read `true`:

```
cmpLockM_verdict : after min i n + 1 steps,
  state = accept iff i < n, tape 0 head at min i n,
  tape 1 head past the index terminator on acceptance
```

and `cmpLockM_verdict_tokInpOK` identifies the accept bit with `tokInpOK n (inp i)` — exactly the
predicate `allInpOK` uses.

**The self-timed reset.** A fixed `k` cannot work for a `CleanRun` machine (it may not depend on the
input length). `cmpResetM` emits one `true` per lockstep advance and then pops that run, moving tape 0
left once per pop, so the rewind is exactly as long as the comparison was. The verdict:

```
cmpResetM_verdict : after 4 * min i n + 3 steps,
  accept = decide (i < n), tape 0 head back at 0 — for every input, no length parameter
```

with `cmpResetM_verdict_tokInpOK` carrying the pure predicate. Item 1 of the plan is complete; the
pass over `encToks ts` (interleaving the tag reader with this comparator) and the clean-run
composition remain.

**Remaining.** A single comparator machine with the reset folded in; the pass over `encToks ts`
interleaving the tag reader with the comparator and its reset, with a list iteration giving accept iff
`allInpOK n ts` (static budget `k = |instance| + 1` suffices since `min i n ≤ n ≤ |x|`); then the
accumulation, count comparison, and clean-run composition. Main build: 98 jobs; no `sorryAx`.

## The index pass: `allInpOK` over the list

`PVNP/GatePass.lean` (770 lines) builds `inpPassM : Machine 2`, a single 9-state control that
interleaves the tag reader with the self-timed comparator. Non-`inp` tokens consume their tag and
return; `inp i` enters the lockstep, compares against the private copy of `n` at tape 0 position 0,
runs the probe/pop reset, and continues; `i ≥ n` halts rejecting; end of input accepts.

The iteration lemma is exact:

```
inpPass_verdict_gen : from the read state at pre ++ encToks rest on tape 1,
  tape 0 = ⟨encNat n ++ r0, 0⟩, blank work,
  after passSum n rest + 1 steps, accept = allInpOK n rest
```

with `passSteps n (inp i) = 4·min i n + 4`, `not ↦ 2`, `and/or ↦ 3`. Failing indices are held
false by `Absorbing.accept_stable` at their earlier halt. `pass_inp_ok` and `pass_inp_fail` give the
per-token phase facts, and `inpPass_start` is the `startCfg` form.

All three checks now have separate machine proofs: the arity scan (`TagScanVerdict`), the gate count
(`countGateM_run_start`), and the index range (`inpPass_verdict_gen`). What remains is their sequential
composition with clean handoffs, and the comparison of the emitted gate count against `s`.

Main build: 100 jobs; no `sorryAx`.

## The budget comparator

`PVNP/GateBudget.lean` (496 lines): `cmpBudgetM : Machine 2` compares the count pass's emitted run
against the unary `s` block on tape 0, locked against the s-terminator.

```
cmpBudgetM_verdict : after 2 * min c s + 4 steps,
  accept = decide (c ≤ s), tape 0 head at n + (s − min c s), tape 1 untouched
cmpBudgetM_verdict_countGate : the instance form, accept = decide (countGate ts ≤ s)
```

The three branch lemmas state the exact work taper after the final phase (`budget_finish_lt/eq/gt`),
including the head cell, which is `false` in every branch.

**The composition picture, stated exactly.** `instDecode_run` → arity scan needs no rewind; the count
pass depends only on tape 1 and the work tape, so the tape-0 budget staging survives it. Open: a
self-timed rewind of tape 1 to 0 between passes, a rewind of tape 0 from `n + (s − min)` after the
budget compare, and the single-control sequencing with the verdict bits combined. `GateEngineResidual
Mg` records a deliberately weak target and is not proved; no `CleanRun` is faked.

Main build: 102 jobs; no `sorryAx`.

## The measure and rewind primitives

`PVNP/GateRewind.lean` (414 lines).

`lenM j : Machine 2` scans input `j` from position 0 and emits one `true` per symbol:

```
lenM_run : after |data| + 1 steps, halted accepting,
  input j = ⟨data, |data|⟩, work.left = replicate |data| true
```

`rewindTo0M j : Machine 2` pops that run and moves input `j` left once per pop:

```
rewindTo0M_run : after 2k + 2 steps, input j pos = p − k (saturating), work.left = []
rewindTo0M_pos_zero : p ≤ k → final position 0
lenM_then_rewind : measure from 0 then rewind returns the head to 0
```

**The composition picture, updated.** The concrete open link is exactly identified: the budget compare
leaves tape 0 at `n + (s − min)` and does not leave a matching unary count, so a position counter (or a
`lenM`-style count of the head offset) is needed before `rewindTo0M 0`; replaying a pass over an
already-advanced tape also cannot be measured by `lenM`, which assumes position 0. The verdict bits
survive rewinds because each check branches to a halt/reject on failure, making the accumulated value
the conjunction. **Counter addendum.** `counter_scan_rewind` packages `lenM 1` as the representative counter pass: on
`encToks rest` it emits exactly `|encToks rest|` trues, and handing that run to `rewindTo0M 1` lands
the head at `0`. `budget_offset_arith`/`budget_offset_arith2` record that the budget's left moves are
`2 + min c s` and recover the final offset `n + (s − min)` from the start; `budget_rewind_zero` is
conditional on a unary run of the *absolute* offset, which no machine yet emits. The budget therefore
still needs a counter-augmented variant (item open), and the other passes need the same one-true-per-bit
emission to be usable with the rewind.

Single-control sequencing, final erasure, and `RestOKGateClean` remain unclaimed.

Main build: 104 jobs; no `sorryAx`.

## The absolute-offset emitter

`PVNP/GateOffset.lean` (286 lines): `offsetEmitM : Machine 2` walks tape 0 from 0 through the n and s
blocks and emits one `true` per traversed cell:

```
offsetEmit_run : after exactly n+s+2 steps, halted at the tt start,
  work.left = replicate (n+s+2) true
```

Since `n+s+2 ≥ n + (s − min c s)`, that run is a valid rewind count for the post-budget tape 0
(`rewindTo0M` saturates), so the budget's absolute-offset gap is closed at the run level.

**The one remaining proof.** The budget's invariants are stated for `work.left = replicate (c−t) true`
with no tail. Generalising them to the marked two-region layout
`replicate (c−t) true ++ [false] ++ replicate (n+s+2) true` (the budget never reads past the marker,
so the verdict is unchanged and the counter survives) is open. With that, the tape-0 handoff is exact:
budget → counter intact → `rewindTo0M 0` → position 0.

The pipeline handoff list is now written theorem by theorem (decode → scan → rewind → count → rewind →
budget → rewind tape 0 → index). Main build: 106 jobs; no `sorryAx`; `RestOKGateClean` unclaimed.

## The marked budget and the tape-0 leg

`PVNP/GateBudgetMarked.lean` (470 lines) generalises the budget to the marked two-region layout
`work.left = replicate (c−t) true ++ [false] ++ counter`:

```
MInv_run : after 2t steps (t ≤ min c s), tape 0 at n+(s−t), marked work left intact
marked_finish_le : c ≤ s → accept, work.left = counter (marker consumed, counter exposed)
marked_finish_gt : s < c → reject, counter intact behind the remaining run and the marker
cmpBudgetM_verdict_marked : verdict decide (c ≤ s), tape 0 at n+(s−min), counter preserved
```

The comparator only ever inspects the head cell of the count run and its immediate tail, so the
marker genuinely shields the counter — that is the proof's content, not an assumption.

**The complete tape-0 leg.**

```
budget_marked_then_rewind : with counter = replicate (n+s+2) true,
  accept = decide (c ≤ s), and if c ≤ s the rewindTo0M 0 handoff puts tape 0 at position 0
  (time (2 min c s + 4) + (2(n+s+2) + 2))
```

so budget → rewind is exact, with the counter supplied by `offsetEmit_run`.

**One residual remains.** The single-machine control transplant / `CleanRun` sequencing of all phases
(and preserving the offset run across decode, or a counter-augmented decode). `RestOKGateClean Mg` is
still unclaimed; no `CleanRun` is faked. Main build: 108 jobs; no `sorryAx`.

## The three-factor decomposition and the conditional assembly

`PVNP/GateDecomp.lean` (134 lines) reduces the sequencing problem to three clean phases.

G1/G2/G3 are defined on **arbitrary** `x, w` following `decInst → takeUnary → parseC`: G1 is the
structural/parse factor (false on any failure), while G2 (`numGates ≤ s`) and G3 (`inputsLt n C`) are
neutral `true` on earlier failure. Then, for every input including malformed codes,

```
gate_decomp       : ((G1 x w && G2 x w) && G3 x w) = restOKGateFn x w
gate_decomp_token : the same conjunction = gateTokenFn x w
```

and the conditional assembly:

```
RestOKGateClean_of_three : CleanRun M1 G1 → CleanRun M2 G2 → CleanRun M3 G3 →
  RestOKGateClean (seqM (seqM M1 M2) M3)
```

by `CleanRun.comp` twice plus the function identity. The `&&` composition is exactly the right shape
because each phase is neutral on inputs an earlier phase rejects.

**The residual is now only the three phase machines.** Each needs malformed-input rejection and an
in-machine cleanup (heads to 0, work all-false) inside one `CleanRun`; the composition, the polynomial
packaging, and the pure decomposition are proved. `RestOKGateClean Mg` remains unclaimed; no `CleanRun`
is faked. Main build: 110 jobs; no `sorryAx`.

## The G1 core and the named phase targets

`PVNP/GateValidate.lean` (83 lines) is a specification round, not a machine round. It proves the
arity side of validation:

```
ValidTokens toks := decide (runToks toks [1] = some [])
valid_encTokList : ValidTokens (encTokList C) = true
valid_nil        : ValidTokens [] = false
```

and re-states the assembly as `RestOKGateClean_of_targets`. The unproved obligations are named as
`Prop`s — `G1ValidatorTarget` (accept = `(parseC fuel bs).isSome` for arbitrary bit regions),
`G1HeaderTarget`, and `G1CleanTarget`/`G2CleanTarget`/`G3CleanTarget` — with the exact rejection cases
listed (malformed tag patterns, index running off the end, stack underflow, non-empty final stack,
trailing bits). No machine is claimed and no `CleanRun` is faked.

This is the honest state: the arity core is proved, the machines that must meet these targets are not.

Main build: 112 jobs; no `sorryAx`.
