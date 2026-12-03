# 33 — Second red-team audit: the sentinel in the product

A second independent audit checked the newest merges (G1 semantics, the variable product, the
selector machine, and the first audit's fixes). Most concerns were unfounded; one was a real
specification defect, now fixed.

## Fixed

**`mulVM_halt_and_len` counted a sentinel.** The theorem
`(run …).work.left.length = a * m` is true, but `work.left` on the halted tape is
`replicate (a*m − 1) true ++ [false]` — the sentinel `false` is counted, and the last product `true`
sits under the head. So `work.left` is *not* `a*m` in unary; only the tape content is. The audit's
`#eval` confirmed both `a=1,m=1 → left=[false]` and `a=2,m=3 → [t,t,t,t,t,f]`.

The fix is to state the semantic fact, which is now proved:

```
mulVM_halt_content : Tape.content (run mulVM (T m a + 1) …) = [false] ++ replicate (a*m) true ++ [false]
```

by cases on `a*m` after the halt-step reduction, with a small `replicate`-snoc identity. Footprint
`[propext, Quot.sound]`. The original length theorem is kept — it is what the Prop asks — and this
theorem supplies the meaning the Prop's name implies.

## Fixed (documentation)

* `CNFSel`'s state chart now records that the `none` arms at states 2, 11, and 14 halt at 17,
  unreachable on canonical inputs, with no step lemmas claimed for them.
* `parseC_large`'s header now says "fuel `|bs| + 1` is enough" rather than the looser "at least the
  block length", and explains why the extra unit is kept.

## Standing, disclosed

`decInst` is total (`decInst_always_some`), so `decInst = none` arms in `G1`/`G2`/`G3` and
`restOKGateFn` are dead and the gate stage has no instance well-formedness check. That is the
specification as written (documented in note 30); adding a guard would be a different predicate.

## Verified sound

* `G1_accepts_trailing` and `G1_accepts_runaway_inp`: both hand-expanded and `#eval`'d; correct.
* `parseC_enc_len_fuel`, `mulVM`'s time `T m a + 1`, and `loop_run`'s coverage of `i ≤ a`
  (including `a=0`, `m=0`): correct.
* `selClauseM_run`'s content, `encCNF_singleton`, and `selClauseM_emits_guard`'s membership: correct;
  `instDecode_layout_decInst` is now substantive; `GateEngineResidual` is gone.
* Library-wide: 567 axiom-footprint lines, all within `propext`/`Quot.sound`/`Classical.choice`.

Main build: 120 jobs.
