# 45 — The disjunct guard driver

`PVNP/CNFDisjunct.lean` (939 lines): `disjunctM : Machine 1` (14 states) emits the whole guard block of
one `orCNF` disjunct in a single left-to-right pass.

## Layout

Input is the selector-spliced clause list

```
disjunctIn y C  = C.flatMap (fun c => encLit y ++ encClause c)
disjunctOut y C = C.flatMap (fun c => encClause (Lit.neg y :: c))
```

The selector code precedes every clause. This is a deliberate layout: with a single selector
(`encLit y ++ encCNF C`) and one read-only input tape, re-reading the selector per clause needs a
counted rewind whose travel is quadratic; the repeated selector makes the source local and keeps the
pass linear. The clause list ends at input exhaustion.

## Results

```
disjunctM_run : after exactly |disjunctIn y C| + 3·|C| + 1 steps, halted at 13,
  work content = disjunctOut y C ++ [false]
disjunctM_emitted : (content).dropLast = disjunctOut y C
disjunctOut_eq_guarded : disjunctOut ⟨i,true⟩ (shiftCNF ds.length C)
  = (guardedClauses i ds.length C).flatMap encClause
disjunctM_emits_guard : ds[i]? = some C →
  content = (guardedClauses i ds.length C).flatMap encClause ++ [false] ∧
  ∀ cl ∈ guardedClauses i ds.length C, cl ∈ orCNF ds
```

The trailing `false` is the blank work cell the head rests on (the machine advances after each write);
`disjunctM_emitted` drops it to give the exact concatenation. Time is `Θ(total input size)` — every
clause is copied exactly once, with the exact count in `[|input|, (7/4)|input| + 1]`.

Supporting lemmas: the 14-state step chart (`d_step0 … d_step12_none/some`), a literal copier
`lit_run`, a clause body parser `body_run` (`bodySteps c = Σ(vₗ+4)+2`), the block core, and the
list induction `run_s0` over `flatMap`.

## What is not built

The single-selector layout, with its quadratic rewind. The driver as built is what the outer
`orCNF` emitter needs per disjunct when the selector is routed along the clause list.

Main build: 142 jobs; footprints `[propext, Quot.sound]` (plus `Classical.choice` on the three mains);
no `sorryAx`.
