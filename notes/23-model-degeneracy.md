# 23 — Our own machine model was degenerate, and it is now proved so

This note records the most consequential finding of the project so far, and the
first one about our own code rather than someone else's claim: the Lean
formalisation in `lean/PVNP/` defined `P` and `NP` so that both were the class of
**all languages**. Every conditional theorem stated over them was vacuous.

It was found by the Karp–Lipton agent, which refused to paper over it, and it is
now repaired. The defect itself is kept as a theorem (`PVNP/Degeneracy.lean`)
rather than deleted, because the failure mode is worth recognising.

## The defect

The original definition (`lean/PVNP/Complexity.lean`, before the repair):

```lean
def PolyTimeK {k : Nat} (len : (Fin k → BinStr) → Nat)
    (f : (Fin k → BinStr) → Bool) : Prop :=
  ∃ (M : Machine k) (deg c : Nat),
    ∀ args : Fin k → BinStr,
      ∃ t : Nat,
        t ≤ c * (len args + 1) ^ deg ∧
        M.isHalt (run M t (startCfg M args)).state = true ∧
        M.accept (run M t (startCfg M args)).state = f args
```

There is no condition that a halting state is terminal. `run M t` is the raw
`t`-fold iteration of `M.step`, so a machine may halt accepting at one time and
halt rejecting at another. The existential `t` is then free to pick whichever
time agrees with `f`.

The witness is two states, both halting, one accepting and one rejecting, with
the control alternating forever (`loopM`, `PVNP/Degeneracy.lean:79`):

```lean
def loopM : Machine 1 where
  Q      := 2
  start  := ⟨0, by decide⟩
  isHalt := fun _ => true
  accept q := q.val == 0
  step q _ w :=
    if q.val == 0 then (⟨1, by decide⟩, w, Dir.N, fun _ => Dir.N)
    else (⟨0, by decide⟩, w, Dir.N, fun _ => Dir.N)
```

At `t = 0` the state is accepting, at `t = 1` rejecting. Take `t = 0` when the
answer is `true` and `t = 1` when it is `false`, both within the constant bound
`1`. Hence, machine-checked:

| theorem | statement |
|---|---|
| `PolyTimeWeak_all` | `∀ f : BinStr → Bool, PolyTimeWeak f` |
| `InPWeak_all` | `∀ L : Language, InPWeak L` |
| `PolyTime2Weak_all` | `∀ V, PolyTime2Weak V` |
| `InNPWeak_all` | `∀ L : Language, InNPWeak L` |
| `InPWeak_subset_PFormula_iff_all` | `(∀ L, InPWeak L → PFormula L) ↔ ∀ L, PFormula L` |
| `NPWeak_subset_PFormula_iff_all` | `(∀ L, InNPWeak L → PFormula L) ↔ ∀ L, PFormula L` |

`PolyTimeWeakK` is the original predicate verbatim, retained for the record.

## Why this is worse than a missing proof

Three textbooks results stated in this repo were **true for the wrong reason**:

* `P ⊆ NP` — true because both are `Language`.
* `InP_compl` (P closed under complement) — true because `InP` holds of `¬L`
  and of `L` independently.
* Karp–Lipton's hypothesis `NP ⊆ P/poly` — it degenerated to "every language
  has polynomial-size circuits", a statement unrelated to `NP`.

The axiom audit could not see any of this. Every one of those theorems reported
a footprint inside `{propext, Classical.choice, Quot.sound}`. `#print axioms`
catches `sorry` and user axioms; it does not catch a definition that makes its
own subject vacuous.

That is a fourth failure mode, distinct from the three in [note 22](22-p-np-claim-audits.md):

1. axiom laundering — the conclusion is assumed;
2. conclusion-as-hypothesis — the theorem is conditional on itself;
3. partial formalisation — the scaffolding is checked, the headline is not;
4. **model degeneracy** — the definitions are checked, the theorems are true,
   and the theorems say nothing.

Only the fourth is invisible to every automated check we run. It is caught by
asking of each hypothesis "is this satisfiable by something non-trivial?" — which
is exactly what `PolyTimeWeak_all` answers.

## The repair

A halting state must be a fixed point of the transition:

```lean
def Absorbing {k : Nat} (M : Machine k) : Prop :=
  ∀ (q : Fin M.Q) (σ : Fin k → Option Bool) (w : Bool),
    M.isHalt q = true → (M.step q σ w).1 = q
```

and `PolyTimeK` now carries `Absorbing M` as a conjunct.

The point is not the extra hypothesis; it is that the hypothesis makes the
verdict well defined. Proved (`PVNP/Complexity.lean`):

* `Absorbing.stepCfg_halt` — no transition leaves a halting state;
* `Absorbing.run_halt_state` — if the machine halts at `t`, then for every `s`,
  the state at `t + s` equals the state at `t`;
* `Absorbing.accept_stable` — consequently the acceptance bit read at any later
  time equals the bit read at `t`.

So the existential `t` in `PolyTimeK` now selects a property of the machine and
its input, not an arbitrary time slot. The repair is closed under the
constructions the development uses: `Absorbing.lift12` (P ⊆ NP) and
`Absorbing.complM` (complement closure), and the concrete machine is verified
(`parityM_absorbing`).

Two sanity conditions are proved rather than assumed:

* the alternating machine is **excluded**: `loopM_not_absorbing : ¬ Absorbing loopM`;
* the repaired predicate is **stronger** than the old one:
  `PolyTime_to_weak : PolyTime f → PolyTimeWeak f`.

What cannot be proved, and is not claimed: that the repaired `P` is *strictly*
smaller than the weak class. That would be a lower bound on a complexity class,
which is the open problem itself. The precise statement available is that the
particular witness which made the old predicate degenerate fails the new
hypothesis.

## What the model still does not establish

The repair fixes the classes, not the gap between them and textbook P/NP:

* `P ⊆ P/poly` is proved only in **advice** form (`InP_subset_PAdvice`); the
  circuit-tableau form is not.
* Karp–Lipton's `Σ₂` verification step remains the hypothesis `KLVerification`.
* `PairBridge` (a two-tape machine evaluating `f (x ++ w)`) remains the missing
  simulation for the general collapse of `Σ_k` to `P`.

Those are honest gaps of the development, stated in the docstrings of
`PVNP/PH.lean` and `PVNP/KarpLipton.lean`. They are not defects of this kind:
their hypotheses are not vacuous, and each is a place where a future construction
has to be supplied.

## A note on how this was found

The defect was found because an agent was asked to prove something *about*
`InP` and discovered its hypothesis held of everything. A development that is
merely "green" — `lake build` succeeds, `#print axioms` reports no `sorryAx` —
would have shipped. The check that catches it is semantic: try to instantiate
the class with something it should not contain.

That check is now part of the build. `PVNP/Degeneracy.lean` compiles the
degenerate model, so any future weakening of `PolyTimeK` that reintroduces the
defect will either fail to reproduce these theorems or will reproduce them
against a predicate explicitly named `Weak`.
