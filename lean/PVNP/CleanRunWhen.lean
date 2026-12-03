/-
Conditional clean runs: the guard-relative refinement of `CleanRun`.

`CleanRun` (PVNP/CleanRun.lean) asks a machine to decide its computand on
*every* input tuple.  That is too strong for a composed pipeline whose later
stages are only ever entered after an earlier stage has already produced a
`true`.  A `G2` phase, for example, only has to be right when the structural
parse `G1` has succeeded; on malformed witnesses it merely has to halt cleanly
so that the sequencer can hand the tape back.

`CleanRunWhen M len f g` records exactly this: on every input the machine halts
in a clean configuration within a polynomial bound, and *when the guard
`f args` holds* its verdict at the first halting time is `g args`.  When the
guard fails the verdict is unconstrained.

The main result is `CleanRun.comp_cond`: a genuine `CleanRun` of `f` followed by
a guard-relative run of `g` (relative to `f`) is a genuine `CleanRun` of
`f && g`.  The guard flows through `&&`: on the branch where `f` is `false` the
conjunction is already `false`, and on the branch where `f` is `true` the second
run's verdict is `g`.  The proof mirrors `CleanRun.comp` step for step, reusing
its `seqM_run_*` simulation lemmas; the only extra ingredient is the guard
hypothesis at the acceptance point.

`CleanRunWhen.comp_cond` is the iterable form: two guard-relative phases under
the same guard compose to a guard-relative phase of the conjunction, so a whole
pipeline of conditional stages can be chained before a final `CleanRun.comp`
against an unconditional stage.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.CleanRun`.
-/
import PVNP.CleanRun

namespace PVNP

variable {k : Nat}

/-! ### The predicate -/

/-- **A guard-relative clean run.**  `M` halts in a clean configuration within
`c * (len args + 1) ^ deg` steps on every input; at its first halting time,
*provided the guard `f args` holds*, the verdict is `g args`.  On inputs where
the guard fails only the halt/cleanliness/time obligations apply. -/
def CleanRunWhen (M : Machine k) (len : (Fin k → BinStr) → Nat)
    (f g : (Fin k → BinStr) → Bool) : Prop :=
  ∃ (deg c : Nat), Absorbing M ∧
    ∀ args : Fin k → BinStr,
      ∃ t : Nat,
        t ≤ c * (len args + 1) ^ deg ∧
        M.isHalt (run M t (startCfg M args)).state = true ∧
        (f args = true → M.accept (run M t (startCfg M args)).state = g args) ∧
        (∀ s : Nat, s < t → M.isHalt (run M s (startCfg M args)).state = false) ∧
        CleanCfg (run M t (startCfg M args))

/-- An unconditional clean run is a guard-relative clean run for the *same*
computand under any guard: when the guard holds the verdict is already right. -/
theorem CleanRun.toCleanRunWhen {M : Machine k} {len : (Fin k → BinStr) → Nat}
    {f g : (Fin k → BinStr) → Bool} (h : CleanRun M len g) :
    CleanRunWhen M len f g := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  exact ⟨t, ht, hhalt, fun _ => hacc, hfirst, hclean⟩

/-- A guard-relative run against the always-true guard is an ordinary clean
run: the correctness hypothesis then applies on every input. -/
theorem CleanRunWhen.toCleanRun {M : Machine k} {len : (Fin k → BinStr) → Nat}
    {g : (Fin k → BinStr) → Bool} (h : CleanRunWhen M len (fun _ => true) g) :
    CleanRun M len g := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  exact ⟨t, ht, hhalt, hacc rfl, hfirst, hclean⟩

/-- A guard-relative run is unchanged by relaxing the length measure. -/
theorem CleanRunWhen.mono {M : Machine k} {len len' : (Fin k → BinStr) → Nat}
    {f g : (Fin k → BinStr) → Bool} (h : CleanRunWhen M len f g)
    (hle : ∀ args, len args ≤ len' args) : CleanRunWhen M len' f g := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  refine ⟨t, ?_, hhalt, hacc, hfirst, hclean⟩
  have h1 : len args + 1 ≤ len' args + 1 := Nat.succ_le_succ (hle args)
  have h2 : (len args + 1) ^ deg ≤ (len' args + 1) ^ deg := Nat.pow_le_pow_left h1 deg
  exact Nat.le_trans ht (Nat.mul_le_mul_left c h2)

/-- Weakening the guard: if every input satisfying `f'` also satisfies `f`, then
a guard-relative run for `f` is a guard-relative run for `f'`. -/
theorem CleanRunWhen.guard_mono {M : Machine k} {len : (Fin k → BinStr) → Nat}
    {f f' g : (Fin k → BinStr) → Bool} (h : CleanRunWhen M len f g)
    (hle : ∀ args, f' args = true → f args = true) :
    CleanRunWhen M len f' g := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  exact ⟨t, ht, hhalt, fun hf' => hacc (hle args hf'), hfirst, hclean⟩

/-! ### A Boolean helper for the acceptance step -/

/-- Conjunction is congruent in its right factor under a guard: if `a = g`
whenever `f = true`, then `f && a = f && g`.  This is the arithmetic content of
`CleanRun.comp_cond`'s verdict: the left factor either annihilates the
conjunction or exposes the guarded factor. -/
theorem bool_and_guard_congr {f a g : Bool} (h : f = true → a = g) :
    (f && a) = (f && g) := by
  rcases f with _ | _
  · rfl
  · rw [h rfl]

/-! ### The conditional composition lemma -/

/-- **Conditional composition of a clean run with a guard-relative run.**

If `M1` cleanly decides `f` and `M2` cleanly halts with the verdict `g`
whenever the guard `f` holds, then `seqM M1 M2` cleanly decides `f && g`.

The proof is `CleanRun.comp`'s proof with the acceptance step made conditional.
The halt, first-halt and cleanliness obligations of the two runs are used
unconditionally (a `CleanRunWhen` supplies them on every input); only the
verdict of `M2` is appealed to under the guard.  The verdict then calculates as

  `M1.accept && M2.accept = f args && M2.accept`,

which is `f args && g args` in both cases: if `f args = false` the left factor
annihilates the `&&`; if `f args = true` the guard hypothesis rewrites
`M2.accept` to `g args`. -/
theorem CleanRun.comp_cond {M1 M2 : Machine k} {len : (Fin k → BinStr) → Nat}
    {f g : (Fin k → BinStr) → Bool} (h1 : CleanRun M1 len f)
    (h2 : CleanRunWhen M2 len f g) :
    CleanRun (seqM M1 M2) len (fun args => f args && g args) := by
  obtain ⟨deg1, c1, hAbs1, hb1⟩ := h1
  obtain ⟨deg2, c2, hAbs2, hb2⟩ := h2
  refine ⟨max deg1 deg2, c1 + c2 + 1, seqM_absorbing M1 M2 hAbs1 hAbs2, ?_⟩
  intro args
  obtain ⟨t1, ht1, hhalt1, hacc1, hfirst1, hclean1⟩ := hb1 args
  obtain ⟨t2, ht2, hhalt2, hacc2, hfirst2, hclean2⟩ := hb2 args
  refine ⟨t1 + 1 + t2, ?_, ?_, ?_, ?_, ?_⟩
  · -- the time bound: the sum of the two, absorbed into one monomial
    let L := (len args + 1) ^ max deg1 deg2
    have hLpos : 0 < len args + 1 := Nat.zero_lt_succ _
    have hp1 : (len args + 1) ^ deg1 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _)
    have hp2 : (len args + 1) ^ deg2 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)
    have h1' : t1 ≤ c1 * L := Nat.le_trans ht1 (Nat.mul_le_mul_left c1 hp1)
    have h2' : t2 ≤ c2 * L := Nat.le_trans ht2 (Nat.mul_le_mul_left c2 hp2)
    have hone : 1 ≤ L := Nat.one_le_pow _ _ hLpos
    have hsum : (t1 + 1) + t2 ≤ (c1 * L + 1) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add h1' (Nat.le_refl 1)) h2'
    have hineq : (c1 * L + 1) + c2 * L ≤ (c1 * L + L) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hone) (Nat.le_refl _)
    have heq : (c1 * L + L) + c2 * L = (c1 + c2 + 1) * L := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans hsum (Nat.le_trans hineq (Nat.le_of_eq heq))
  · -- halts at the horizon
    exact seqM_run_halt M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hhalt2
  · -- accepts exactly when `f && g`
    rw [seqM_run_accept M1 M2 args t1 t2 hfirst1 hhalt1 hclean1, hacc1]
    exact bool_and_guard_congr hacc2
  · -- first halts at the horizon
    exact seqM_run_first M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hfirst2
  · -- ends clean
    exact seqM_run_clean M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hclean2

/-- The polynomial-time consequence: `seqM M1 M2` decides `f && g` in
polynomial time. -/
theorem CleanRun.comp_cond_polyTimeK {M1 M2 : Machine k}
    {len : (Fin k → BinStr) → Nat} {f g : (Fin k → BinStr) → Bool}
    (h1 : CleanRun M1 len f) (h2 : CleanRunWhen M2 len f g) :
    PolyTimeK len (fun args => f args && g args) :=
  (CleanRun.comp_cond h1 h2).toPolyTimeK

/-- **Iterated conditional composition.**  Two guard-relative phases under the
same guard compose to a guard-relative phase whose computand is the conjunction.
Every obligation (halt, first-halt, cleanliness) is unconditional, so the
`seqM_run_*` simulation lemmas apply directly; only the verdict is conditional.
This lets a whole pipeline of conditional stages be sequenced before it is
closed against a final unconditional `CleanRun` via `CleanRun.comp_cond`. -/
theorem CleanRunWhen.comp_cond {M1 M2 : Machine k} {len : (Fin k → BinStr) → Nat}
    {f g1 g2 : (Fin k → BinStr) → Bool} (h1 : CleanRunWhen M1 len f g1)
    (h2 : CleanRunWhen M2 len f g2) :
    CleanRunWhen (seqM M1 M2) len f (fun args => g1 args && g2 args) := by
  obtain ⟨deg1, c1, hAbs1, hb1⟩ := h1
  obtain ⟨deg2, c2, hAbs2, hb2⟩ := h2
  refine ⟨max deg1 deg2, c1 + c2 + 1, seqM_absorbing M1 M2 hAbs1 hAbs2, ?_⟩
  intro args
  obtain ⟨t1, ht1, hhalt1, hacc1, hfirst1, hclean1⟩ := hb1 args
  obtain ⟨t2, ht2, hhalt2, hacc2, hfirst2, hclean2⟩ := hb2 args
  refine ⟨t1 + 1 + t2, ?_, ?_, ?_, ?_, ?_⟩
  · let L := (len args + 1) ^ max deg1 deg2
    have hLpos : 0 < len args + 1 := Nat.zero_lt_succ _
    have hp1 : (len args + 1) ^ deg1 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _)
    have hp2 : (len args + 1) ^ deg2 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)
    have h1' : t1 ≤ c1 * L := Nat.le_trans ht1 (Nat.mul_le_mul_left c1 hp1)
    have h2' : t2 ≤ c2 * L := Nat.le_trans ht2 (Nat.mul_le_mul_left c2 hp2)
    have hone : 1 ≤ L := Nat.one_le_pow _ _ hLpos
    have hsum : (t1 + 1) + t2 ≤ (c1 * L + 1) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add h1' (Nat.le_refl 1)) h2'
    have hineq : (c1 * L + 1) + c2 * L ≤ (c1 * L + L) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hone) (Nat.le_refl _)
    have heq : (c1 * L + L) + c2 * L = (c1 + c2 + 1) * L := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans hsum (Nat.le_trans hineq (Nat.le_of_eq heq))
  · exact seqM_run_halt M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hhalt2
  · -- verdict, only under the guard
    intro hf
    rw [seqM_run_accept M1 M2 args t1 t2 hfirst1 hhalt1 hclean1, hacc1 hf, hacc2 hf]
  · exact seqM_run_first M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hfirst2
  · exact seqM_run_clean M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hclean2

/-- **A guard-relative pair is unconditional once the guard is.**  If both
phases are guard-relative to the *same* guard and that guard holds on every
input, the composition decides the conjunction outright.  This is the bridge
back to `PolyTimeK` for a pipeline whose guard is vacuous. -/
theorem CleanRunWhen.comp_cond_polyTimeK {M1 M2 : Machine k}
    {len : (Fin k → BinStr) → Nat} {g1 g2 : (Fin k → BinStr) → Bool}
    (h1 : CleanRunWhen M1 len (fun _ => true) g1)
    (h2 : CleanRunWhen M2 len (fun _ => true) g2) :
    PolyTimeK len (fun args => g1 args && g2 args) :=
  (CleanRunWhen.comp_cond h1 h2).toCleanRun.toPolyTimeK

/-! ### Non-vacuity

`CleanRunWhen` is not vacuous, and it genuinely extends `CleanRun`: the
immediate-accept machine is a clean run of `true`, hence a guard-relative run of
`true` under any guard; and `moveCleanM` (the machine that moves its work head)
is a guard-relative run of `true` under any guard and any guard value, since its
verdict is `true`.  Both are `CleanRun`s, so they also witness the equivalence
`CleanRun M len g ↔ CleanRunWhen M len (fun _ => true) g` proved above. -/

/-- `acceptNowM` is a guard-relative clean run of `true` under any guard. -/
theorem acceptNowM_cleanRunWhen (k : Nat) (len : (Fin k → BinStr) → Nat)
    (f : (Fin k → BinStr) → Bool) :
    CleanRunWhen (acceptNowM k) len f (fun _ => true) :=
  CleanRun.toCleanRunWhen (acceptNowM_cleanRun k len)

/-- `moveCleanM` is a guard-relative clean run of `true` under any guard.  Its
`CleanRun` witness is stated at length measure `fun _ => 0`, so relax that to the
requested `len` first. -/
theorem moveCleanM_cleanRunWhen (len : (Fin 1 → BinStr) → Nat)
    (f : (Fin 1 → BinStr) → Bool) :
    CleanRunWhen moveCleanM len f (fun _ => true) :=
  CleanRun.toCleanRunWhen
    (CleanRun.mono (moveCleanM_cleanRun (fun _ => 0)) (fun _ => Nat.zero_le _))

/-! ### Axiom footprints -/

#print axioms CleanRun.toCleanRunWhen
#print axioms CleanRunWhen.toCleanRun
#print axioms CleanRunWhen.mono
#print axioms CleanRunWhen.guard_mono
#print axioms CleanRun.comp_cond
#print axioms CleanRun.comp_cond_polyTimeK
#print axioms CleanRunWhen.comp_cond
#print axioms CleanRunWhen.comp_cond_polyTimeK
#print axioms acceptNowM_cleanRunWhen
#print axioms moveCleanM_cleanRunWhen

end PVNP
