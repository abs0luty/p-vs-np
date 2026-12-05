# 61 — Second quantum audit: two prose points, no substantive defects

An independent audit re-checked the corrected quantum files (`Deutsch.lean`,
`BernsteinVazirani.lean`) after the barrier and probability fixes.

## Fixed

1. `Deutsch.lean` called the task a "promise problem"; the file actually defines computation of
   `f 0 ⊕ f 1` for **every** `f`, with no promise anywhere in `answer`/`finalState`/`DTree.correct`.
   Both occurrences now say "function problem (no promise)".
2. `BernsteinVazirani.lean`'s header said amplitudes are "real with zero √2-part, i.e. `a b = 0`";
   zero √2-part is sufficient, not equivalent. Now "hence `a b = 0`".

## Verified sound

* The corrected barrier prose is accurate: query-complexity separation only, the problem is in `P^A`,
  and Simon/recursive Fourier sampling are cited for the language-level separations.
* Every `prob` application lies in the safe class (zero √2-part or zero rational part); no theorem
  quantifies the extraction over general amplitudes.
* Both classical lower bounds are valid, including the BV fibre adversary and the depth-2 tree.
* Axiom hygiene: exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `native_decide`,
  no project-defined axioms; both files are pure Lean core (no imports).
* The audition's conditional items (DJ, CNFPin, Khrapchenko) did not exist at its snapshot; they were
  audited by the merge checks and, for DJ and Khrapchenko, by their own statement-level verification.
