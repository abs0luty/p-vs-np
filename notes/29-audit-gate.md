# 29 — Red-team audit of the gate stage

An independent audit (read-only over `lean/`, re-running the build and expanding statements by hand)
checked the gate-stage chain, CleanRun, the CNF bounds, and axiom hygiene. Findings, with what was
done about each.

## Confirmed and fixed

**1. `instDecode_layout_decInst` was vacuous.** The old statement's second conjunct was
`∃ P Q, P = replicate s true ∧ Q = replicate n true ∧ P.length = s ∧ Q.length = n` — true for all
`n, s`, mentioning no run or tape, while the docstring claimed it tied the run to `decInst`. It has
been restated to relate the actual run outputs: the run's work tape is
`replicate s true ++ false :: replicate n true`, and the input head is at `n + s + 2` (the start of
`tt`), alongside `decInst (encInst n s tt) = some (n, s, tt)`.

**2. `GateEngineResidual` was misleading dead code.** It asserted only that a machine halts at a
fixed time on empty arguments — none of the five verdict bits, no correctness — while its name implied
the composed engine. Deleted.

**3. Two verdict docstrings oversold halting.** `TagScanVerdict` and `ScanMachineVerdict` said the
scan "halts with acceptance ..." but export only the accept bit at the horizon. The halting state is
fixed inside each proof (`scanTagM_end`, the underflow lemmas) but is not a conjunct of the theorem.
Both docstrings now say acceptance-at-the-horizon and note the halt fact is not exported. Exporting
`isHalt` conjuncts is deferred to the composition work, where `CleanRun` needs them.

## Confirmed and standing (disclosed, not defects)

**4. The gate stage is not realized by a concrete machine.** `RestOKGateClean_of_three`,
`RestOKGateClean_of_targets`, and `RestOKGateClean_of_engine` are valid implications whose hypotheses
— three phase `CleanRun`s, or the engine existence `Prop`s — have no inhabitants in the repository.
`MCSPLocalCorePolyTime` is never discharged. This is the known residual, and the notes say so; the
audit is right that the assembly theorems must not be read as the engine existing.

**5. The staged-config verdicts are phase lemmas.** `scanTagM_verdict_eq_runToks` is stated on the
hand-built `tagStart ts`, and `cmpLockM_verdict`/`countGateM_run` hypothesize heads at prescribed
positions. No theorem produces those stagings from a `startCfg` run end-to-end. That is the handoff
work, not a false statement; the docstrings now describe them as phase verdicts.

## Checked and found sound

**6. `CleanRun` is non-vacuous and composes.** `moveCleanM_cleanRun` is a genuine moved-head clean
run (work `AllFalse`, heads at 0, first halt at `t = 1`); `CleanRun.comp` composes exactly `f && g`
with the stated bound; `Tape.Agree` survives `stepCfg`, and `seqM_base2` reconstructs `startCfg M2`
from M1's clean heads-at-0. No gap found.

**7. The CNF exponents are correct, not accidentally small.**
`tapeNetlist2_gatesLength_poly` genuinely achieves `6·max deg 1 + 1`, and `witnessLenCNF_polySize`
yields `max degW 1 + (6·max degT 1 + 1)·max degW 1`; each inequality was expanded by hand.

**8. Axiom hygiene is clean.** Re-elaborating every file with `#print axioms` (1,044 footprint
entries) yields only `propext`, `Quot.sound`, `Classical.choice`; no `sorry`, `axiom`, `admit`, or
`native_decide` in code.

## Consequence for the work order

The audit sharpens the residual: the next real deliverable is the phase machines themselves, and any
verdict used in a `CleanRun` composition must export its `isHalt` conjunct. The engine is conditional
until then, and the README/notes say so.
