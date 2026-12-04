# 50 — The CNF list indexer

`PVNP/CNFIndex.lean` (1385 lines): `indexM : Machine 1` (23 states) extracts the i-th CNF from a
serialised list in one forward pass.

## Layout

```
encNat n   = 1^n 0
encList ds = encNat ds.length ++ ds.flatMap encCNF
input      = encNat i ++ encList ds
```

Index first. With one read-only input tape this is the only layout that avoids a scan-to-end and
rewind: the unary index is accumulated as a work-tape down-counter, the list's count prefix is skipped,
and a boundary loop pops one counter cell per block — skipped structurally while `true`, copied when
`false` (the target).

## Results

```
decList_encList : decList (encList ds) = some ds

indexM_run : on encNat |bl| ++ encList (bl ++ C :: rest), halts in
  idxSteps bl C rest = (|bl|+1) + (|bl++C::rest|+1) + Σ_{D∈bl}(|encCNF D|+2) + 2 + |encCNF C|
  with content = replicate (|bl|+1) false ++ encCNF C ++ [false]

indexM_run_index : ds[i]? = some C → content = replicate (i+1) false ++ encCNF C ++ [false]
indexM_extracts : extracted (run …).work i = encCNF C
```

`extracted T i = (content T).drop (i+1) |>.dropLast` removes the spent unary index cells and the blank
head cell, so the extracted word is exactly `encCNF C`. Time is linear in the input prefix through the
target block plus its length — the exact count is stated, not just an order.

Supporting lemmas: per-block skip and copy cycles (literal-, clause-, and CNF-level), the loop
`indexM_loop`, and the list drop/length helpers. Footprints `[propext, Quot.sound]`;
`indexM_absorbing` `[propext]`. No `Classical.choice`, no `sorryAx`.

The only design caveat is the documented index-first layout (rather than list-first), which is what
makes the single pass possible. Main build: 148 jobs.
