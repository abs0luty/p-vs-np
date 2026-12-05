# 58 — The `pinInputs` emitter

`PVNP/CNFPin.lean` (594 lines): `pinM : Machine 1` (12 states) emits the unit clauses that pin the
instance bits, the step `verifierCNF` uses to fix `x` inside each disjunct.

## The pure target

From the actual definition in `PVNP/CookLevinNet.lean`:

```
pinInputs N b σ = (List.range b).map (fun i => [⟨N.gates.length + i, σ i⟩])
```

so at `b = x.length`, `σ = bitOf x` it is the clause list forcing external input `i` to `bitOf x i`:

```
pinLitsOf g x = (List.range x.length).map (fun i => ⟨g+i, bitOf x i⟩)
pinInputs_eq_pinLitsOf : pinInputs N x.length (bitOf x) = (pinLitsOf N.gates.length x).map (fun l => [l])
```

## The machine

Input: the pre-serialised pin literals `pinIn lits = lits.flatMap encLit` (the `disjunctM` convention,
so the base offset `g` arrives as unary variable codes rather than being recomputed — recomputing it
from bare `x` is inherently quadratic in output size). Output: `pinOut lits`, the clause-serialised
unit clauses.

```
pinM_run : on pinIn lits, halts in pinSteps lits = Σ pinLitSteps + 1 steps with
  content = pinOut lits ++ [false]
pinM_emitted : dropLast content = pinOut lits
pinM_emits_pinInputs : dropLast content = (pinInputs N x.length (bitOf x)).flatMap encClause
pinM_encCNF : encCNF (pinInputs N x.length (bitOf x)) = [true,true] ++ dropLast content ++ [false,false]
encCNF_append_pinInputs : encCNF (A ++ pinInputs …) = [true,true] ++ A.flatMap encClause
                                                           ++ dropLast content ++ [false,false]
```

The last two splice the emitted block into any preceding clause body (e.g. `tseitinNet N`), which is
exactly what `padded_sat_iff`/`verifierCNF` need. Linearity: `pinSteps_eq` gives the exact count
`|pinIn| + 4·|lits| + 1`, and `pinSteps_le` bounds it by `2·|pinIn| + 1`.

Footprints `[propext]`/`[propext, Quot.sound]`; no `sorryAx`.

## Residual

The upstream stage that emits `pinIn (pinLitsOf g x)` from `x` plus the netlist gate count is not
built. Everything downstream of that layout is exact. Main build: 156 jobs.
