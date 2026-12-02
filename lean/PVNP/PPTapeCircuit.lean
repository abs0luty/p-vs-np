/-
A **compute circuit** for the run of a one-input-tape machine, over the fanout
netlist syntax of `PVNP.CircuitDAG`.

`PVNP.Tableau` supplies a circuit that *checks* a supplied run.  The present
file supplies the missing construction: a netlist whose inputs are the bits of
`x` (plus constants) and whose gates **compute the configuration after each
step**, layer by layer.  Each layer is the same fixed local transition applied
to the previous layer, so the netlist is a composition of `T` identical step
gadgets.

The work tape is represented by an explicit cell array of `2*T+1` cells centred
at the starting head, together with a one-hot head position; the input head is
a one-hot position in `0 .. T`.  This is exactly enough for `T` steps, because
a head moves at most one cell per step.  A configuration is thus a fixed vector
of `Q + (T+1) + 2*(2*T+1)` Boolean registers, and one step is a fixed Boolean
function of that vector.

Main results (namespace `PVNP.PPTapeCircuit`):
  * `Expr.emitEnv_eval` / `emitAll_correct` -- the netlist realises the layer
    semantics;
  * `build_correct` -- after `T` layers every register equals the encoding of
    `absRun T A0`;
  * `tapeCircuit_eval` -- the accept bit of the netlist equals the machine's
    accept bit on the computed run;
  * `tapeCircuit_numGates_le` -- the explicit polynomial size bound;
  * `tapeCircuit_wellFormed`, `tapeCircuit_inputsBelow`.

No `sorry`, no `axiom`, no `native_decide`; imports are pure Lean 4 core plus
the project's own `PVNP.CircuitDAG`.
-/
import PVNP.CircuitDAG

namespace PVNP
namespace PPTapeCircuit

/-! ## Expressions over global inputs, register wires, and constants

We compile a small expression language into `Gate` lists.  A leaf `inp i` reads
the external input `i`; a leaf `reg j` reads register `j` of the previous layer,
whose absolute gate index is supplied by an *environment* `env : List Nat`.
This indirection is what lets the same gadget be re-used verbatim at every
layer: only the environment changes. -/

inductive Expr where
  /-- External input bit `i`. -/
  | inp (i : Nat)
  /-- Previous-layer register `j`. -/
  | reg (j : Nat)
  /-- Boolean constant. -/
  | cf (b : Bool)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
deriving Repr

namespace Expr

/-- Evaluation against a concrete register vector `v` (registers are looked up
by index). -/
def evalV (σ : Nat → Bool) (v : List Bool) : Expr → Bool
  | inp i => σ i
  | reg j => v.getD j false
  | cf b => b
  | and a b => a.evalV σ v && b.evalV σ v
  | or a b => a.evalV σ v || b.evalV σ v
  | not a => !(a.evalV σ v)

/-- Evaluation against a netlist value list `vals` and an environment mapping
register indices to absolute gate indices. -/
def evalEnv (σ : Nat → Bool) (vals : List Bool) (env : List Nat) : Expr → Bool
  | inp i => σ i
  | reg j => vals.getD (env.getD j 0) false
  | cf b => b
  | and a b => a.evalEnv σ vals env && b.evalEnv σ vals env
  | or a b => a.evalEnv σ vals env || b.evalEnv σ vals env
  | not a => !(a.evalEnv σ vals env)

/-- Every register leaf of `e` has index below `R`. -/
def RegsBelow (R : Nat) : Expr → Prop
  | inp _ => True
  | reg j => j < R
  | cf _ => True
  | and a b => RegsBelow R a ∧ RegsBelow R b
  | or a b => RegsBelow R a ∧ RegsBelow R b
  | not a => RegsBelow R a

/-- External input `i` occurs in `e`. -/
def HasInp (i : Nat) : Expr → Prop
  | inp j => i = j
  | reg _ => False
  | cf _ => False
  | and a b => HasInp i a ∨ HasInp i b
  | or a b => HasInp i a ∨ HasInp i b
  | not a => HasInp i a

/-- All register references resolve to an environment entry below `k`. -/
def SubEnv (env : List Nat) (k : Nat) : Expr → Prop
  | inp _ => True
  | reg j => ∃ r, env[j]? = some r ∧ r < k
  | cf _ => True
  | and a b => SubEnv env k a ∧ SubEnv env k b
  | or a b => SubEnv env k a ∧ SubEnv env k b
  | not a => SubEnv env k a

theorem SubEnv.mono {env : List Nat} {k k' : Nat} :
    ∀ {e : Expr}, e.SubEnv env k → k ≤ k' → e.SubEnv env k' := by
  intro e
  induction e with
  | inp i => intro _ _; trivial
  | cf b => intro _ _; trivial
  | reg j =>
      intro h hk
      obtain ⟨r, hr, hlt⟩ := h
      exact ⟨r, hr, Nat.lt_of_lt_of_le hlt hk⟩
  | and a b iha ihb =>
      intro h hk
      exact ⟨iha h.1 hk, ihb h.2 hk⟩
  | or a b iha ihb =>
      intro h hk
      exact ⟨iha h.1 hk, ihb h.2 hk⟩
  | not a iha => intro h hk; exact iha h hk

theorem regsBelow_subEnv {R : Nat} {env : List Nat} {k : Nat} :
    ∀ {e : Expr}, e.RegsBelow R →
      (∀ (j : Nat), j < R → ∃ (r : Nat), env[j]? = some r ∧ r < k) →
      e.SubEnv env k := by
  intro e
  induction e with
  | inp i => intro _ _; trivial
  | cf b => intro _ _; trivial
  | reg j => intro hb henv; exact henv j hb
  | and a b iha ihb =>
      intro h henv; exact ⟨iha h.1 henv, ihb h.2 henv⟩
  | or a b iha ihb =>
      intro h henv; exact ⟨iha h.1 henv, ihb h.2 henv⟩
  | not a iha => intro h henv; exact iha h henv

/-- Compile `e` at absolute position `k`, resolving `reg j` through `env`.
Returns the new gates and the absolute index of the value of `e`. -/
def emitEnv : Expr → List Nat → Nat → List Gate × Nat
  | inp i, _, k => ([Gate.inp i], k)
  | reg j, env, _ => ([], env.getD j 0)
  | cf b, _, k => ([Gate.const b], k)
  | and a b, env, k =>
      let ra := emitEnv a env k
      let rb := emitEnv b env (k + ra.1.length)
      (ra.1 ++ rb.1 ++ [Gate.and ra.2 rb.2],
        k + ra.1.length + rb.1.length)
  | or a b, env, k =>
      let ra := emitEnv a env k
      let rb := emitEnv b env (k + ra.1.length)
      (ra.1 ++ rb.1 ++ [Gate.or ra.2 rb.2],
        k + ra.1.length + rb.1.length)
  | not a, env, k =>
      let ra := emitEnv a env k
      (ra.1 ++ [Gate.not ra.2], k + ra.1.length)

/-- Number of non-input gates an expression contributes. -/
def weight : Expr → Nat
  | inp _ => 0
  | reg _ => 0
  | cf _ => 1
  | and a b => a.weight + b.weight + 1
  | or a b => a.weight + b.weight + 1
  | not a => a.weight + 1

theorem weight_nonneg (e : Expr) : 0 ≤ e.weight := Nat.zero_le _

/-- Gate values of the appended list begin with `vals` unchanged. -/
theorem evalListAux_prefix (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    (Netlist.evalListAux gs vals σ).take vals.length = vals := by
  induction gs generalizing vals with
  | nil => simp [Netlist.evalListAux]
  | cons g gs ih =>
      show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take vals.length = vals
      have hle : vals.length ≤ (vals ++ [Gate.eval vals σ g]).length := by
        simp [List.length_append]
      have h1 : (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take vals.length
          = ((Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take
                (vals ++ [Gate.eval vals σ g]).length).take vals.length := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [h1, ih (vals ++ [Gate.eval vals σ g])]
      show (vals ++ [Gate.eval vals σ g]).take vals.length = vals
      rw [List.take_append]
      simp [List.take_length]

theorem evalListAux_singleton_eq (g : Gate) (vals : List Bool) (σ : Nat → Bool) :
    Netlist.evalListAux [g] vals σ = vals ++ [Gate.eval vals σ g] := rfl

/-- Extensionality of `evalV` in the register vector, for leaf lookups. -/
theorem evalV_ext {v₁ v₂ : List Bool} {σ : Nat → Bool} :
    ∀ {e : Expr}, e.RegsBelow v₁.length →
      (∀ j, j < v₁.length → v₂.getD j false = v₁.getD j false) →
      e.evalV σ v₂ = e.evalV σ v₁ := by
  intro e
  induction e with
  | inp i => intro _ _; rfl
  | cf b => intro _ _; rfl
  | reg j =>
      intro hb h
      show v₂.getD j false = v₁.getD j false
      exact h j hb
  | and a b iha ihb =>
      intro hb h
      show (a.evalV σ v₂ && b.evalV σ v₂) = (a.evalV σ v₁ && b.evalV σ v₁)
      rw [iha hb.1 h, ihb hb.2 h]
  | or a b iha ihb =>
      intro hb h
      show (a.evalV σ v₂ || b.evalV σ v₂) = (a.evalV σ v₁ || b.evalV σ v₁)
      rw [iha hb.1 h, ihb hb.2 h]
  | not a iha =>
      intro hb h
      show (!(a.evalV σ v₂)) = (!(a.evalV σ v₁))
      rw [iha hb h]

/-- Extensionality of `evalEnv`: if two value lists agree on all environment
targets occurring in `e`, the values agree. -/
theorem evalEnv_ext {vals₁ vals₂ : List Bool} {env : List Nat} {σ : Nat → Bool} :
    ∀ {e : Expr}, e.SubEnv env vals₁.length →
      (∀ (j r : Nat), env[j]? = some r → r < vals₁.length →
        vals₂.getD r false = vals₁.getD r false) →
      e.evalEnv σ vals₂ env = e.evalEnv σ vals₁ env := by
  intro e
  induction e with
  | inp i => intro _ _; rfl
  | cf b => intro _ _; rfl
  | reg j =>
      intro hsub h
      obtain ⟨r, hr, hlt⟩ := hsub
      show vals₂.getD (env.getD j 0) false = vals₁.getD (env.getD j 0) false
      simpa [List.getD_eq_getElem?_getD, hr] using h j r hr hlt
  | and a b iha ihb =>
      intro hsub h
      show (a.evalEnv σ vals₂ env && b.evalEnv σ vals₂ env)
        = (a.evalEnv σ vals₁ env && b.evalEnv σ vals₁ env)
      rw [iha hsub.1 h, ihb hsub.2 h]
  | or a b iha ihb =>
      intro hsub h
      show (a.evalEnv σ vals₂ env || b.evalEnv σ vals₂ env)
        = (a.evalEnv σ vals₁ env || b.evalEnv σ vals₁ env)
      rw [iha hsub.1 h, ihb hsub.2 h]
  | not a iha =>
      intro hsub h
      show (!(a.evalEnv σ vals₂ env)) = (!(a.evalEnv σ vals₁ env))
      rw [iha hsub h]

/-- If the value list already agrees with `v` through `env`, then `evalEnv`
agrees with `evalV`. -/
theorem evalEnv_eq_evalV {vals : List Bool} {v : List Bool} {env : List Nat}
    {σ : Nat → Bool} :
    ∀ {e : Expr}, e.RegsBelow v.length →
      (∀ j, j < v.length → vals.getD (env.getD j 0) false = v.getD j false) →
      e.evalEnv σ vals env = e.evalV σ v := by
  intro e
  induction e with
  | inp i => intro _ _; rfl
  | cf b => intro _ _; rfl
  | reg j => intro hb h; exact h j hb
  | and a b iha ihb =>
      intro hb h
      show (a.evalEnv σ vals env && b.evalEnv σ vals env)
        = (a.evalV σ v && b.evalV σ v)
      rw [iha hb.1 h, ihb hb.2 h]
  | or a b iha ihb =>
      intro hb h
      show (a.evalEnv σ vals env || b.evalEnv σ vals env)
        = (a.evalV σ v || b.evalV σ v)
      rw [iha hb.1 h, ihb hb.2 h]
  | not a iha =>
      intro hb h
      show (!(a.evalEnv σ vals env)) = (!(a.evalV σ v))
      rw [iha hb h]

/-- The emitted index is a valid position in the extended value list. -/
theorem emitEnv_index_lt (e : Expr) (env : List Nat) (k : Nat)
    (h : e.SubEnv env k) :
    (e.emitEnv env k).2 < k + (e.emitEnv env k).1.length := by
  induction e generalizing k with
  | inp i => simp [emitEnv]
  | cf b => simp [emitEnv]
  | reg j =>
      obtain ⟨r, hr, hlt⟩ := h
      show env.getD j 0 < k + ([] : List Gate).length
      simpa [List.getD_eq_getElem?_getD, hr] using hlt
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      have ia := iha k ha
      have hb' : b.SubEnv env (k + (emitEnv a env k).1.length) :=
        hb.mono (Nat.le_add_right k _)
      have ib := ihb (k + (emitEnv a env k).1.length) hb'
      dsimp only [emitEnv]
      simp only [List.length_append, List.length_singleton]
      omega
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      have ia := iha k ha
      have hb' : b.SubEnv env (k + (emitEnv a env k).1.length) :=
        hb.mono (Nat.le_add_right k _)
      have ib := ihb (k + (emitEnv a env k).1.length) hb'
      dsimp only [emitEnv]
      simp only [List.length_append, List.length_singleton]
      omega
  | not a iha =>
      have ia := iha k h
      dsimp only [emitEnv]
      simp only [List.length_append, List.length_singleton]
      omega

/-- **Emitter correctness.**  On a well-scoped expression, the value at the
returned index in the extended value list is the expression's value. -/
theorem emitEnv_eval (e : Expr) (env : List Nat) (k : Nat) (vals : List Bool)
    (σ : Nat → Bool) (hsub : e.SubEnv env k) (hlen : vals.length = k) :
    (Netlist.evalListAux (e.emitEnv env k).1 vals σ).getD (e.emitEnv env k).2 false
      = e.evalEnv σ vals env := by
  induction e generalizing k vals with
  | inp i =>
      dsimp only [emitEnv, evalEnv]
      rw [show Netlist.evalListAux [Gate.inp i] vals σ = vals ++ [σ i] from rfl]
      rw [← hlen]
      simpa using (PVNP.getD_append_right vals [σ i] 0)
  | cf b =>
      dsimp only [emitEnv, evalEnv]
      rw [show Netlist.evalListAux [Gate.const b] vals σ = vals ++ [b] from rfl]
      rw [← hlen]
      simpa using (PVNP.getD_append_right vals [b] 0)
  | reg j =>
      dsimp only [emitEnv, evalEnv]
      rfl
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := hsub
      dsimp only [emitEnv, evalEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      generalize hV1_def : Netlist.evalListAux ra.1 vals σ = V1
      have hV1len : V1.length = k + ra.1.length := by
        rw [← hV1_def, Netlist.evalListAux_length, hlen]
        omega
      have hVa : V1 = vals ++ V1.drop vals.length := by
        rw [← hV1_def]
        have hpre := evalListAux_prefix ra.1 vals σ
        calc Netlist.evalListAux ra.1 vals σ
            = (Netlist.evalListAux ra.1 vals σ).take vals.length
                ++ (Netlist.evalListAux ra.1 vals σ).drop vals.length :=
              (List.take_append_drop vals.length _).symm
          _ = vals ++ (Netlist.evalListAux ra.1 vals σ).drop vals.length := by rw [hpre]
      have hb' : b.SubEnv env (k + ra.1.length) := by
        rw [← hra_def]
        exact hb.mono (Nat.le_add_right k _)
      have hra : V1.getD ra.2 false = a.evalEnv σ vals env := by
        have h := iha k vals ha hlen
        rw [hra_def] at h
        rw [hV1_def] at h
        exact h
      have ihb' : (Netlist.evalListAux rb.1 V1 σ).getD rb.2 false
          = b.evalEnv σ V1 env := by
        have h := ihb (k + ra.1.length) V1 hb' (by rw [hV1len])
        rw [hrb_def] at h
        exact h
      have hbExt : b.evalEnv σ V1 env = b.evalEnv σ vals env := by
        refine evalEnv_ext (show b.SubEnv env vals.length from hlen ▸ hb) ?_
        intro j r hr hlt
        rw [hVa]
        exact PVNP.getD_append_left hlt
      have hraIndex : ra.2 < V1.length := by
        rw [hV1len]
        have h := emitEnv_index_lt a env k ha
        rw [hra_def] at h
        exact h
      simp only [List.append_assoc]
      rw [Netlist.evalListAux_append]
      rw [Netlist.evalListAux_append]
      rw [hV1_def]
      show (Netlist.evalListAux [Gate.and ra.2 rb.2]
              (Netlist.evalListAux rb.1 V1 σ) σ).getD
            (k + ra.1.length + rb.1.length) false
          = (a.evalEnv σ vals env && b.evalEnv σ vals env)
      have hidxlen : (Netlist.evalListAux rb.1 V1 σ).length
          = k + ra.1.length + rb.1.length := by
        rw [Netlist.evalListAux_length, hV1len]
        omega
      rw [evalListAux_singleton_eq]
      rw [← hidxlen, PVNP.getD_snoc]
      simp only [Gate.eval]
      have h1 : (Netlist.evalListAux rb.1 V1 σ).getD ra.2 false
          = a.evalEnv σ vals env := by
        have hZ : Netlist.evalListAux rb.1 V1 σ
            = V1 ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length := by
          have hpre := evalListAux_prefix rb.1 V1 σ
          calc Netlist.evalListAux rb.1 V1 σ
              = (Netlist.evalListAux rb.1 V1 σ).take V1.length
                  ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length :=
                (List.take_append_drop V1.length _).symm
            _ = V1 ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length := by rw [hpre]
        rw [hZ, PVNP.getD_append_left hraIndex]
        exact hra
      have h2 : (Netlist.evalListAux rb.1 V1 σ).getD rb.2 false
          = b.evalEnv σ vals env := by
        rw [ihb', hbExt]
      rw [h1, h2]
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := hsub
      dsimp only [emitEnv, evalEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      generalize hV1_def : Netlist.evalListAux ra.1 vals σ = V1
      have hV1len : V1.length = k + ra.1.length := by
        rw [← hV1_def, Netlist.evalListAux_length, hlen]
        omega
      have hVa : V1 = vals ++ V1.drop vals.length := by
        rw [← hV1_def]
        have hpre := evalListAux_prefix ra.1 vals σ
        calc Netlist.evalListAux ra.1 vals σ
            = (Netlist.evalListAux ra.1 vals σ).take vals.length
                ++ (Netlist.evalListAux ra.1 vals σ).drop vals.length :=
              (List.take_append_drop vals.length _).symm
          _ = vals ++ (Netlist.evalListAux ra.1 vals σ).drop vals.length := by rw [hpre]
      have hb' : b.SubEnv env (k + ra.1.length) := by
        rw [← hra_def]
        exact hb.mono (Nat.le_add_right k _)
      have hra : V1.getD ra.2 false = a.evalEnv σ vals env := by
        have h := iha k vals ha hlen
        rw [hra_def] at h
        rw [hV1_def] at h
        exact h
      have ihb' : (Netlist.evalListAux rb.1 V1 σ).getD rb.2 false
          = b.evalEnv σ V1 env := by
        have h := ihb (k + ra.1.length) V1 hb' (by rw [hV1len])
        rw [hrb_def] at h
        exact h
      have hbExt : b.evalEnv σ V1 env = b.evalEnv σ vals env := by
        refine evalEnv_ext (show b.SubEnv env vals.length from hlen ▸ hb) ?_
        intro j r hr hlt
        rw [hVa]
        exact PVNP.getD_append_left hlt
      have hraIndex : ra.2 < V1.length := by
        rw [hV1len]
        have h := emitEnv_index_lt a env k ha
        rw [hra_def] at h
        exact h
      simp only [List.append_assoc]
      rw [Netlist.evalListAux_append]
      rw [Netlist.evalListAux_append]
      rw [hV1_def]
      show (Netlist.evalListAux [Gate.or ra.2 rb.2]
              (Netlist.evalListAux rb.1 V1 σ) σ).getD
            (k + ra.1.length + rb.1.length) false
          = (a.evalEnv σ vals env || b.evalEnv σ vals env)
      have hidxlen : (Netlist.evalListAux rb.1 V1 σ).length
          = k + ra.1.length + rb.1.length := by
        rw [Netlist.evalListAux_length, hV1len]
        omega
      rw [evalListAux_singleton_eq]
      rw [← hidxlen, PVNP.getD_snoc]
      simp only [Gate.eval]
      have h1 : (Netlist.evalListAux rb.1 V1 σ).getD ra.2 false
          = a.evalEnv σ vals env := by
        have hZ : Netlist.evalListAux rb.1 V1 σ
            = V1 ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length := by
          have hpre := evalListAux_prefix rb.1 V1 σ
          calc Netlist.evalListAux rb.1 V1 σ
              = (Netlist.evalListAux rb.1 V1 σ).take V1.length
                  ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length :=
                (List.take_append_drop V1.length _).symm
            _ = V1 ++ (Netlist.evalListAux rb.1 V1 σ).drop V1.length := by rw [hpre]
        rw [hZ, PVNP.getD_append_left hraIndex]
        exact hra
      have h2 : (Netlist.evalListAux rb.1 V1 σ).getD rb.2 false
          = b.evalEnv σ vals env := by
        rw [ihb', hbExt]
      rw [h1, h2]
  | not a iha =>
      dsimp only [emitEnv, evalEnv]
      generalize hra_def : emitEnv a env k = ra
      have hra : (Netlist.evalListAux ra.1 vals σ).getD ra.2 false
          = a.evalEnv σ vals env := by
        have h := iha k vals hsub hlen
        rw [hra_def] at h
        exact h
      have hlen' : (Netlist.evalListAux ra.1 vals σ).length = k + ra.1.length := by
        rw [Netlist.evalListAux_length, hlen]
        omega
      rw [Netlist.evalListAux_append]
      show (Netlist.evalListAux [Gate.not ra.2]
              (Netlist.evalListAux ra.1 vals σ) σ).getD (k + ra.1.length) false
          = (!(a.evalEnv σ vals env))
      rw [evalListAux_singleton_eq]
      rw [← hlen', PVNP.getD_snoc]
      show (!((Netlist.evalListAux ra.1 vals σ).getD ra.2 false))
          = (!(a.evalEnv σ vals env))
      rw [hra]


/-- Every emitted gate reads only inputs already read by the expression. -/
theorem emitEnv_inputsBelow (e : Expr) (env : List Nat) (k b : Nat) :
    (∀ i, e.HasInp i → i < b) →
    ∀ g ∈ (e.emitEnv env k).1, g.inputsBelow b := by
  induction e generalizing k with
  | inp i =>
      intro h g hg
      dsimp only [emitEnv] at hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact h i rfl
  | cf _ =>
      intro h g hg
      dsimp only [emitEnv] at hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact trivial
  | reg _ =>
      intro h g hg
      dsimp only [emitEnv] at hg
      exact absurd hg (by simp)
  | and a b iha ihb =>
      intro h g hg
      dsimp only [emitEnv] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact iha k (fun i hi => h i (Or.inl hi)) g hg
        · exact ihb (k + (emitEnv a env k).1.length)
            (fun i hi => h i (Or.inr hi)) g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact trivial
  | or a b iha ihb =>
      intro h g hg
      dsimp only [emitEnv] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact iha k (fun i hi => h i (Or.inl hi)) g hg
        · exact ihb (k + (emitEnv a env k).1.length)
            (fun i hi => h i (Or.inr hi)) g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact trivial
  | not a iha =>
      intro h g hg
      dsimp only [emitEnv] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact iha k (fun i hi => h i hi) g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact trivial

/-- Total non-input gates emitted. -/
theorem emitEnv_numGates (e : Expr) (env : List Nat) (k : Nat) :
    sumNat ((e.emitEnv env k).1.map Gate.numGates) = e.weight := by
  induction e generalizing k with
  | inp i => simp [emitEnv, weight, sumNat, Gate.numGates]
  | reg j => simp [emitEnv, weight, sumNat, Gate.numGates]
  | cf b => simp [emitEnv, weight, sumNat, Gate.numGates]
  | and a b iha ihb =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      simp only [List.append_assoc, List.map_append, sumNat_append]
      have h1 : sumNat (List.map Gate.numGates ra.1) = a.weight := by
        have := iha k; rw [hra_def] at this; exact this
      have h2 : sumNat (List.map Gate.numGates rb.1) = b.weight := by
        have := ihb (k + ra.1.length); rw [hrb_def] at this; exact this
      rw [h1, h2]
      simp [weight, sumNat, Gate.numGates]
      omega
  | or a b iha ihb =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      simp only [List.append_assoc, List.map_append, sumNat_append]
      have h1 : sumNat (List.map Gate.numGates ra.1) = a.weight := by
        have := iha k; rw [hra_def] at this; exact this
      have h2 : sumNat (List.map Gate.numGates rb.1) = b.weight := by
        have := ihb (k + ra.1.length); rw [hrb_def] at this; exact this
      rw [h1, h2]
      simp [weight, sumNat, Gate.numGates]
      omega
  | not a iha =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      simp only [List.append_assoc, List.map_append, sumNat_append]
      have h1 : sumNat (List.map Gate.numGates ra.1) = a.weight := by
        have := iha k; rw [hra_def] at this; exact this
      rw [h1]
      simp [weight, sumNat, Gate.numGates]

/-- Well-formedness of the emitted gates, given a well-scoped expression. -/
theorem emitEnv_wellFormed (e : Expr) (env : List Nat) (k : Nat)
    (h : e.SubEnv env k) :
    Netlist.WellFormedFrom k (e.emitEnv env k).1 := by
  induction e generalizing k with
  | inp i => simp [emitEnv, Netlist.WellFormedFrom, Gate.WellFormedAt]
  | cf b => simp [emitEnv, Netlist.WellFormedFrom, Gate.WellFormedAt]
  | reg j =>
      obtain ⟨r, hr, hlt⟩ := h
      dsimp only [emitEnv]
      trivial
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      simp only [List.append_assoc]
      rw [Netlist.wellFormedFrom_append]
      refine ⟨?_, ?_⟩
      · have := iha k ha; rw [hra_def] at this; exact this
      · rw [Netlist.wellFormedFrom_append]
        refine ⟨?_, ?_⟩
        · have := ihb (k + ra.1.length) (hb.mono (Nat.le_add_right k _))
          rw [hrb_def] at this; exact this
        · rw [Netlist.wellFormedFrom_singleton]
          simp only [Gate.WellFormedAt]
          have h1 := emitEnv_index_lt a env k ha
          rw [hra_def] at h1
          have h2 := emitEnv_index_lt b env (k + ra.1.length)
            (hb.mono (Nat.le_add_right k _))
          rw [hrb_def] at h2
          omega
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      simp only [List.append_assoc]
      rw [Netlist.wellFormedFrom_append]
      refine ⟨?_, ?_⟩
      · have := iha k ha; rw [hra_def] at this; exact this
      · rw [Netlist.wellFormedFrom_append]
        refine ⟨?_, ?_⟩
        · have := ihb (k + ra.1.length) (hb.mono (Nat.le_add_right k _))
          rw [hrb_def] at this; exact this
        · rw [Netlist.wellFormedFrom_singleton]
          simp only [Gate.WellFormedAt]
          have h1 := emitEnv_index_lt a env k ha
          rw [hra_def] at h1
          have h2 := emitEnv_index_lt b env (k + ra.1.length)
            (hb.mono (Nat.le_add_right k _))
          rw [hrb_def] at h2
          omega
  | not a iha =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      rw [Netlist.wellFormedFrom_append]
      refine ⟨?_, ?_⟩
      · have := iha k h; rw [hra_def] at this; exact this
      · rw [Netlist.wellFormedFrom_singleton]
        simp only [Gate.WellFormedAt]
        have h1 := emitEnv_index_lt a env k h
        rw [hra_def] at h1
        omega


/-! ## Contiguous segments of a cell function

The work-tape array is split into a left part and a right part relative to the
head.  `seg f a b` is `[f a, f a+1, ..., f (b-1)]`. -/

def seg (f : Nat → Bool) (a b : Nat) : List Bool :=
  (List.range (b - a)).map (fun i => f (a + i))

theorem seg_length (f : Nat → Bool) (a b : Nat) : (seg f a b).length = b - a := by
  simp [seg]

theorem seg_congr (f g : Nat → Bool) (a b : Nat)
    (h : ∀ i, a ≤ i → i < b → f i = g i) : seg f a b = seg g a b := by
  unfold seg
  apply List.map_congr_left
  intro i hi
  apply h
  · omega
  · have := List.mem_range.mp hi
    omega

theorem seg_succ_end (f : Nat → Bool) (a b : Nat) (hab : a ≤ b) :
    seg f a (b + 1) = seg f a b ++ [f b] := by
  unfold seg
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append]
  simp [show a + (b - a) = b by omega]

theorem seg_succ_start (f : Nat → Bool) (a b : Nat) (hab : a < b) :
    seg f a b = f a :: seg f (a + 1) b := by
  unfold seg
  have hsub : b - a = (b - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  show f (a + (i + 1)) = f (a + 1 + i)
  rw [show a + (i + 1) = a + 1 + i by omega]

theorem seg_const (c : Bool) (a b : Nat) :
    seg (fun _ => c) a b = List.replicate (b - a) c := by
  unfold seg
  simp [List.map_const']

/-- Left part of the tape relative to the head: cell `wh-1` first. -/
def leftOf (f : Nat → Bool) (wh : Nat) : List Bool := (seg f 0 wh).reverse

/-- Right part of the tape relative to the head, over the array `wh+1 .. hi`. -/
def rightOf (f : Nat → Bool) (wh hi : Nat) : List Bool := seg f (wh + 1) hi

theorem leftOf_zero (f : Nat → Bool) : leftOf f 0 = [] := by
  simp [leftOf, seg]

theorem leftOf_cons (f : Nat → Bool) (wh : Nat) :
    leftOf f (wh + 1) = f wh :: leftOf f wh := by
  unfold leftOf
  rw [seg_succ_end f 0 wh (Nat.zero_le _)]
  simp

theorem leftOf_headD (f : Nat → Bool) (wh : Nat) (h : 0 < wh) :
    (leftOf f wh).headD false = f (wh - 1) := by
  have hwh : wh = (wh - 1) + 1 := by omega
  rw [hwh, leftOf_cons]
  simp

theorem leftOf_tail (f : Nat → Bool) (wh : Nat) (h : 0 < wh) :
    (leftOf f wh).tail = leftOf f (wh - 1) := by
  have hwh : wh = (wh - 1) + 1 := by omega
  rw [hwh, leftOf_cons]
  simp

theorem rightOf_length (f : Nat → Bool) (wh hi : Nat) :
    (rightOf f wh hi).length = hi - (wh + 1) := seg_length f _ _

theorem rightOf_succ_start (f : Nat → Bool) (wh hi : Nat) (h : wh + 1 < hi) :
    rightOf f wh hi = f (wh + 1) :: rightOf f (wh + 1) hi :=
  seg_succ_start f (wh + 1) hi h

theorem rightOf_headD (f : Nat → Bool) (wh hi : Nat) (h : wh + 1 < hi) :
    (rightOf f wh hi).headD false = f (wh + 1) := by
  rw [rightOf_succ_start f wh hi h]; simp

theorem rightOf_tail (f : Nat → Bool) (wh hi : Nat) (h : wh + 1 < hi) :
    (rightOf f wh hi).tail = rightOf f (wh + 1) hi := by
  rw [rightOf_succ_start f wh hi h]; simp

theorem leftOf_congr (f g : Nat → Bool) (wh : Nat)
    (h : ∀ i, i < wh → f i = g i) : leftOf f wh = leftOf g wh := by
  unfold leftOf
  rw [seg_congr f g 0 wh (fun i _ hib => h i (by omega))]

theorem rightOf_congr (f g : Nat → Bool) (wh hi : Nat)
    (h : ∀ i, wh + 1 ≤ i → i < hi → f i = g i) : rightOf f wh hi = rightOf g wh hi :=
  seg_congr f g (wh + 1) hi h

/-! ## The absolute configuration model

We track the work tape as a cell function on absolute positions together with
the head position `wh`; the starting head is the centre of a `2*T+1` array. -/

structure AbsCfg (M : Machine 1) where
  st : Fin M.Q
  ipos : Nat
  x : BinStr
  cells : Nat → Bool
  wh : Nat

/-- Head motion on a natural position, matching `InTape.moveL`'s truncation
(and, for the work head, used only away from the boundaries). -/
def shiftHead (h : Nat) : Dir → Nat
  | Dir.L => h - 1
  | Dir.R => h + 1
  | Dir.N => h

def absRead {M : Machine 1} (A : AbsCfg M) : Option Bool :=
  if A.ipos < A.x.length then some (A.x.getD A.ipos false) else none

def absCell {M : Machine 1} (A : AbsCfg M) : Bool := A.cells A.wh

def absStep {M : Machine 1} (A : AbsCfg M) : AbsCfg M :=
  let s := M.step A.st (fun _ => absRead A) (absCell A)
  { st := s.1
    ipos := shiftHead A.ipos (s.2.2.2 0)
    x := A.x
    cells := fun p => if p = A.wh then s.2.1 else A.cells p
    wh := shiftHead A.wh s.2.2.1 }

def absRun {M : Machine 1} : Nat → AbsCfg M → AbsCfg M
  | 0, A => A
  | n + 1, A => absRun n (absStep A)

/-- Starting absolute configuration on input `x`, with the work head at the
centre `T` of a blank `2*T+1` array. -/
def startAbs (M : Machine 1) (x : BinStr) (T : Nat) : AbsCfg M :=
  { st := M.start, ipos := 0, x := x, cells := fun _ => false, wh := T }

/-- Number of registers encoding one configuration. -/
def regCount (Q T : Nat) : Nat := Q + (T + 1) + (2 * T + 1) + (2 * T + 1)

/-- The `j`-th register bit of an absolute configuration. -/
def encAt {M : Machine 1} (T : Nat) (A : AbsCfg M) (j : Nat) : Bool :=
  if j < M.Q then decide (A.st.val = j)
  else if j < M.Q + (T + 1) then decide (A.ipos = (j - M.Q))
  else if j < M.Q + (T + 1) + (2 * T + 1) then A.cells (j - (M.Q + (T + 1)))
  else if j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1) then
    decide (A.wh = (j - (M.Q + (T + 1) + (2 * T + 1))))
  else false

/-- The full register vector of a configuration. -/
def enc {M : Machine 1} (T : Nat) (A : AbsCfg M) : List Bool :=
  (List.range (regCount M.Q T)).map (encAt T A)

theorem range_map_getD {α : Type} (n : Nat) (f : Nat → α) (j : Nat) (d : α) :
    ((List.range n).map f).getD j d = if j < n then f j else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < n
  · rw [List.getElem?_range h]; simp [h]
  · have hle : n ≤ j := by omega
    rw [List.getElem?_eq_none (by simpa using hle)]; simp [h]

theorem enc_getD {M : Machine 1} (T : Nat) (A : AbsCfg M) (j : Nat)
    (hj : j < regCount M.Q T) : (enc T A).getD j false = encAt T A j := by
  unfold enc
  rw [range_map_getD]
  simp [hj]

theorem decide_eq_comm (a b : Nat) : decide (a = b) = decide (b = a) := by
  by_cases h : a = b
  · subst h; simp
  · have h2 : b ≠ a := fun hv => h hv.symm
    simp [h, h2]

/-- Reconstruct the zipper tape from the absolute cell array. -/
def workOf {M : Machine 1} (T : Nat) (A : AbsCfg M) : Tape :=
  { left := leftOf A.cells A.wh
    cell := A.cells A.wh
    right := rightOf A.cells A.wh (2 * T + 1) }

/-- Decode an absolute configuration into a genuine configuration. -/
def toConfig {M : Machine 1} (T : Nat) (A : AbsCfg M) : Config 1 M where
  state := A.st
  inputs := fun _ => ⟨A.x, A.ipos⟩
  work := workOf T A


def paddedStart (M : Machine 1) (T : Nat) (x : BinStr) : Config 1 M :=
  { state := M.start
    inputs := fun _ => ⟨x, 0⟩
    work := { left := List.replicate T false, cell := false,
              right := List.replicate T false } }

theorem toConfig_startAbs (M : Machine 1) (T : Nat) (x : BinStr) :
    toConfig T (startAbs M x T) = paddedStart M T x := by
  unfold toConfig paddedStart startAbs workOf leftOf rightOf
  rw [show (seg (fun _ => false) 0 T).reverse = List.replicate T false from by
        rw [seg_const]; simp [List.reverse_replicate]]
  rw [show seg (fun _ => false) (T + 1) (2 * T + 1) = List.replicate T false from by
        rw [seg_const]; congr 1; omega]

theorem absRead_eq_read {M : Machine 1} (T : Nat) (A : AbsCfg M) :
    InTape.read ((toConfig T A).inputs 0) = absRead A := by
  simp only [toConfig, InTape.read, absRead]
  by_cases h : A.ipos < A.x.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have hle : A.x.length ≤ A.ipos := by omega
    simp [h, List.getElem?_eq_none hle]

theorem workOf_N {M : Machine 1} (T : Nat) (st : Fin M.Q) (ipos : Nat)
    (xx : BinStr) (A : AbsCfg M) (wr : Bool) :
    workOf T { st := st, ipos := ipos, x := xx,
               cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh }
      = { left := (workOf T A).left, cell := wr, right := (workOf T A).right } := by
  unfold workOf
  dsimp only []
  rw [Tape.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply leftOf_congr; intro i hi
    have hi' : i < A.wh := by simpa using hi
    simp [show i ≠ A.wh by omega]
  · simp
  · apply rightOf_congr; intro i h1 h2
    have h1' : A.wh + 1 ≤ i := by simpa using h1
    simp [show i ≠ A.wh by omega]

theorem workOf_R {M : Machine 1} (T : Nat) (st : Fin M.Q) (ipos : Nat)
    (xx : BinStr) (A : AbsCfg M) (wr : Bool) (h : A.wh < 2 * T) :
    workOf T { st := st, ipos := ipos, x := xx,
               cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh + 1 }
      = { left := wr :: (workOf T A).left,
          cell := (workOf T A).right.headD false,
          right := (workOf T A).right.tail } := by
  unfold workOf
  dsimp only []
  rw [Tape.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [leftOf_cons]
    congr 1
    · simp
    · apply leftOf_congr; intro i hi
      have hi' : i < A.wh := by simpa using hi
      simp [show i ≠ A.wh by omega]
  · simp only [show A.wh + 1 ≠ A.wh by omega, if_false]
    rw [rightOf_headD _ _ _ (by omega)]
  · rw [rightOf_tail _ A.wh (2 * T + 1) (by omega)]
    apply rightOf_congr; intro i h1 h2
    have h1' : A.wh + 1 + 1 ≤ i := by simpa using h1
    simp [show i ≠ A.wh by omega]

theorem workOf_L {M : Machine 1} (T : Nat) (st : Fin M.Q) (ipos : Nat)
    (xx : BinStr) (A : AbsCfg M) (wr : Bool) (h0 : 0 < A.wh)
    (hhi : A.wh < 2 * T + 1) :
    workOf T { st := st, ipos := ipos, x := xx,
               cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh - 1 }
      = { left := (workOf T A).left.tail,
          cell := (workOf T A).left.headD false,
          right := wr :: (workOf T A).right } := by
  unfold workOf
  dsimp only []
  rw [Tape.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [leftOf_tail _ A.wh h0]
    apply leftOf_congr; intro i hi
    have hi' : i < A.wh - 1 := by simpa using hi
    simp [show i ≠ A.wh by omega]
  · rw [leftOf_headD _ A.wh h0]
    simp [show A.wh - 1 ≠ A.wh by omega]
  · rw [rightOf_succ_start _ (A.wh - 1) (2 * T + 1) (by omega)]
    rw [show A.wh - 1 + 1 = A.wh by omega]
    congr 1
    · simp
    · apply rightOf_congr; intro i h1 h2
      have h1' : A.wh + 1 ≤ i := by simpa using h1
      simp [show i ≠ A.wh by omega]

/-- One abstract step commutes with decoding.  The bounds on `wh` are exactly
the two sides at which a head move would leave the `2*T+1` array. -/
theorem toConfig_absStep {M : Machine 1} (T : Nat) (A : AbsCfg M)
    (h0 : 0 < A.wh) (hhi : A.wh < 2 * T) :
    toConfig T (absStep A) = stepCfg M (toConfig T A) := by
  have hread : (fun i : Fin 1 => InTape.read ((toConfig T A).inputs i))
      = (fun _ => absRead A) := by
    funext i
    rw [fin1_eq i]
    exact absRead_eq_read T A
  have hstep : M.step (toConfig T A).state
        (fun i => InTape.read ((toConfig T A).inputs i)) (toConfig T A).work.cell
      = M.step A.st (fun _ => absRead A) (absCell A) := by
    rw [hread]; rfl
  simp only [stepCfg, absStep]
  rw [hstep]
  generalize hs : M.step A.st (fun _ => absRead A) (absCell A) = s
  obtain ⟨qt, wr, wd, idir⟩ := s
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    rw [fin1_eq i]
    cases h : idir 0 <;> simp [h, toConfig, InTape.move, InTape.moveL, InTape.moveR, shiftHead]
  · cases wd with
    | N =>
        simp only [toConfig, shiftHead]
        rw [workOf_N]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]
    | R =>
        simp only [toConfig, shiftHead]
        rw [workOf_R _ _ _ _ A wr hhi]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]
    | L =>
        simp only [toConfig, shiftHead]
        rw [workOf_L _ _ _ _ A wr h0 (by omega)]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]


/-! ## Selection combinators over expressions -/

def muxE (s t e : Expr) : Expr := Expr.or (Expr.and s t) (Expr.and (Expr.not s) e)

theorem bool_mux_identity (b t e : Bool) :
    ((b && t) || (!b && e)) = (if b = true then t else e) := by
  cases b <;> simp

theorem evalV_mux (s t e : Expr) (σ : Nat → Bool) (v : List Bool) :
    (muxE s t e).evalV σ v
      = if s.evalV σ v then t.evalV σ v else e.evalV σ v :=
  bool_mux_identity _ _ _

/-- Nested mux selecting `val h` when `bits h` is the unique true bit among
`0 .. n-1`. -/
def selExpr : Nat → (Nat → Expr) → (Nat → Expr) → Expr
  | 0, _, _ => Expr.cf false
  | n + 1, bits, val => muxE (bits n) (val n) (selExpr n bits val)

theorem selExpr_eval (n : Nat) (bits val : Nat → Expr) (σ : Nat → Bool)
    (v : List Bool) (h : Nat) (hh : h < n)
    (hb : ∀ i, i < n → (bits i).evalV σ v = decide (i = h)) :
    (selExpr n bits val).evalV σ v = (val h).evalV σ v := by
  induction n generalizing h with
  | zero => omega
  | succ m ih =>
      change (muxE (bits m) (val m) (selExpr m bits val)).evalV σ v
          = (val h).evalV σ v
      rw [evalV_mux]
      rw [hb m (by omega)]
      by_cases hm : m = h
      · subst hm
        simp
      · have hdec : decide (m = h) = false := by simp [hm]
        rw [show (if decide (m = h) then (val m).evalV σ v
                else (selExpr m bits val).evalV σ v)
              = (selExpr m bits val).evalV σ v from by rw [hdec]; simp]
        exact ih h (by omega) (fun i hi => hb i (by omega))

theorem bitOf_eq_getD (w : BinStr) (i : Nat) : bitOf w i = w.getD i false := by
  simp [bitOf, List.getD_eq_getElem?_getD]

theorem some_if_bool (b : Bool) :
    (if b then some true else some false) = (some b : Option Bool) := by
  cases b <;> simp

/-! ## Register layout and literal expressions -/

def stateBit (M : Machine 1) (q : Nat) : Expr := Expr.reg q

def inBit (M : Machine 1) (T p : Nat) : Expr := Expr.reg (M.Q + p)

def cellBit (M : Machine 1) (T p : Nat) : Expr := Expr.reg (M.Q + (T + 1) + p)

def wheadBit (M : Machine 1) (T p : Nat) : Expr :=
  Expr.reg (M.Q + (T + 1) + (2 * T + 1) + p)

theorem enc_stateBit (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (i : Nat) (hi : i < M.Q) :
    (stateBit M i).evalV σ (enc T A) = decide (i = A.st.val) := by
  show (enc T A).getD i false = decide (i = A.st.val)
  rw [enc_getD T A i (by unfold regCount; omega)]
  unfold encAt
  rw [if_pos hi]
  exact decide_eq_comm _ _

theorem enc_inBit (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p : Nat) (hp : p < T + 1) :
    (inBit M T p).evalV σ (enc T A) = decide (p = A.ipos) := by
  show (enc T A).getD (M.Q + p) false = decide (p = A.ipos)
  rw [enc_getD T A (M.Q + p) (by unfold regCount; omega)]
  unfold encAt
  rw [if_neg (by omega), if_pos (by omega)]
  have hidx : M.Q + p - M.Q = p := by omega
  rw [hidx]
  exact decide_eq_comm _ _

theorem enc_cellBit (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p : Nat) (hp : p < 2 * T + 1) :
    (cellBit M T p).evalV σ (enc T A) = A.cells p := by
  show (enc T A).getD (M.Q + (T + 1) + p) false = A.cells p
  rw [enc_getD T A (M.Q + (T + 1) + p) (by unfold regCount; omega)]
  unfold encAt
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem enc_wheadBit (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p : Nat) (hp : p < 2 * T + 1) :
    (wheadBit M T p).evalV σ (enc T A) = decide (p = A.wh) := by
  show (enc T A).getD (M.Q + (T + 1) + (2 * T + 1) + p) false = decide (p = A.wh)
  rw [enc_getD T A (M.Q + (T + 1) + (2 * T + 1) + p) (by unfold regCount; omega)]
  unfold encAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hidx : M.Q + (T + 1) + (2 * T + 1) + p - (M.Q + (T + 1) + (2 * T + 1)) = p := by
    omega
  rw [hidx]
  exact decide_eq_comm _ _

def readNoneExpr (M : Machine 1) (T n : Nat) : Expr :=
  selExpr (T + 1) (inBit M T) (fun p => Expr.cf (decide (n ≤ p)))

def readTrueExpr (M : Machine 1) (T n : Nat) : Expr :=
  selExpr (T + 1) (inBit M T) (fun p => if p < n then Expr.inp p else Expr.cf false)

def cellAtHeadExpr (M : Machine 1) (T : Nat) : Expr :=
  selExpr (2 * T + 1) (wheadBit M T) (cellBit M T)

theorem eval_readNone (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (hipos : A.ipos < T + 1) :
    (readNoneExpr M T n).evalV σ (enc T A) = decide (n ≤ A.ipos) := by
  unfold readNoneExpr
  rw [selExpr_eval (T + 1) (inBit M T) (fun p => Expr.cf (decide (n ≤ p)))
        σ (enc T A) A.ipos hipos (fun i hi => enc_inBit M T A σ i hi)]
  rfl

theorem eval_readTrue (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (hipos : A.ipos < T + 1) :
    (readTrueExpr M T n).evalV σ (enc T A)
      = (if A.ipos < n then σ A.ipos else false) := by
  unfold readTrueExpr
  rw [selExpr_eval (T + 1) (inBit M T)
        (fun p => if p < n then Expr.inp p else Expr.cf false)
        σ (enc T A) A.ipos hipos (fun i hi => enc_inBit M T A σ i hi)]
  by_cases h : A.ipos < n <;> simp [h, Expr.evalV]

theorem eval_cellAtHead (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (hwh : A.wh < 2 * T + 1) :
    (cellAtHeadExpr M T).evalV σ (enc T A) = A.cells A.wh := by
  unfold cellAtHeadExpr
  rw [selExpr_eval (2 * T + 1) (wheadBit M T) (cellBit M T)
        σ (enc T A) A.wh hwh (fun i hi => enc_wheadBit M T A σ i hi)]
  rw [enc_cellBit M T A σ A.wh hwh]

def readMux (M : Machine 1) (T n : Nat) (f : Option Bool → Expr) : Expr :=
  muxE (readNoneExpr M T n) (f none)
    (muxE (readTrueExpr M T n) (f (some true)) (f (some false)))

def cellMux (M : Machine 1) (T : Nat) (f : Bool → Expr) : Expr :=
  muxE (cellAtHeadExpr M T) (f true) (f false)

theorem absRead_sel (M : Machine 1) (n : Nat) (A : AbsCfg M)
    (σ : Nat → Bool) (hσ : σ = bitOf A.x) (hn : n = A.x.length) :
    absRead A
      = (if decide (n ≤ A.ipos) then none
         else if (if A.ipos < n then σ A.ipos else false) then some true
         else some false) := by
  unfold absRead
  rw [← hn]
  by_cases h : A.ipos < n
  · have hnle : ¬ (n ≤ A.ipos) := by omega
    have hs : σ A.ipos = A.x.getD A.ipos false := by rw [hσ, bitOf_eq_getD]
    simp [h, hnle, hs, some_if_bool]
  · have hge : n ≤ A.ipos := by omega
    simp [h, hge]

theorem readMux_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (f : Option Bool → Expr) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) :
    (readMux M T n f).evalV σ (enc T A) = (f (absRead A)).evalV σ (enc T A) := by
  unfold readMux
  rw [evalV_mux, eval_readNone M T n A σ hipos, evalV_mux,
      eval_readTrue M T n A σ hipos]
  rw [absRead_sel M n A σ hσ hn]
  by_cases h1 : decide (n ≤ A.ipos) = true
  · simp [h1]
  · by_cases h2 : (if A.ipos < n then σ A.ipos else false) = true
    · simp [h1, h2]
    · simp [h1, h2]

theorem cellMux_eval (M : Machine 1) (T : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (f : Bool → Expr) (hwh : A.wh < 2 * T + 1) :
    (cellMux M T f).evalV σ (enc T A) = (f (absCell A)).evalV σ (enc T A) := by
  unfold cellMux absCell
  rw [evalV_mux, eval_cellAtHead M T A σ hwh]
  cases A.cells A.wh <;> rfl

def transMux (M : Machine 1) (T n : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Bool → Expr) : Expr :=
  selExpr M.Q (stateBit M) (fun q =>
    if hq : q < M.Q then
      readMux M T n (fun r => cellMux M T (fun w => mk ⟨q, hq⟩ r w))
    else Expr.cf false)

theorem transMux_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (mk : (q : Fin M.Q) → Option Bool → Bool → Expr)
    (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (transMux M T n mk).evalV σ (enc T A)
      = (mk A.st (absRead A) (absCell A)).evalV σ (enc T A) := by
  unfold transMux
  rw [selExpr_eval M.Q (stateBit M)
        (fun q => if hq : q < M.Q then
            readMux M T n (fun r => cellMux M T (fun w => mk ⟨q, hq⟩ r w))
          else Expr.cf false)
        σ (enc T A) A.st.val A.st.isLt
        (fun i hi => enc_stateBit M T A σ i hi)]
  rw [dif_pos A.st.isLt]
  rw [readMux_eval M T n A σ (fun r => cellMux M T (fun w => mk A.st r w)) hσ hn hipos]
  rw [cellMux_eval M T A σ (fun w => mk A.st (absRead A) w) hwh]



/-! ## The step gadget's register expressions -/

def nextStateExpr (M : Machine 1) (T n : Nat) (q' : Fin M.Q) : Expr :=
  transMux M T n
    (fun q r w => Expr.cf (decide ((M.step q (fun _ => r) w).1 = q')))

def writeExpr (M : Machine 1) (T n : Nat) : Expr :=
  transMux M T n (fun q r w => Expr.cf (M.step q (fun _ => r) w).2.1)

def workDirExpr (M : Machine 1) (T n : Nat) (d : Dir) : Expr :=
  transMux M T n
    (fun q r w => Expr.cf (decide ((M.step q (fun _ => r) w).2.2.1 = d)))

def inputDirExpr (M : Machine 1) (T n : Nat) (d : Dir) : Expr :=
  transMux M T n
    (fun q r w => Expr.cf (decide ((M.step q (fun _ => r) w).2.2.2 0 = d)))

def nextCellExpr (M : Machine 1) (T n : Nat) (p : Nat) : Expr :=
  muxE (wheadBit M T p) (writeExpr M T n) (cellBit M T p)

/-- The one-hot target test for a head move: the head at `h` lands on `p'`
exactly when the shift equals `p'`. -/
def targetExpr (de : Dir → Expr) (p' h : Nat) : Expr :=
  Expr.or
    (Expr.and (Expr.cf (decide (h = p'))) (de Dir.N))
    (Expr.or
      (Expr.and (Expr.cf (decide (h + 1 = p'))) (de Dir.R))
      (Expr.and (Expr.cf (decide (h - 1 = p'))) (de Dir.L)))

def nextWHeadExpr (M : Machine 1) (T n : Nat) (p' : Nat) : Expr :=
  selExpr (2 * T + 1) (wheadBit M T)
    (fun h => targetExpr (workDirExpr M T n) p' h)

def nextInHeadExpr (M : Machine 1) (T n : Nat) (p' : Nat) : Expr :=
  selExpr (T + 1) (inBit M T)
    (fun h => targetExpr (inputDirExpr M T n) p' h)

/-- The register expression at global index `j` of one step layer. -/
def stepAtExpr (M : Machine 1) (T n : Nat) (j : Nat) : Expr :=
  if h : j < M.Q then nextStateExpr M T n ⟨j, h⟩
  else if j < M.Q + (T + 1) then nextInHeadExpr M T n (j - M.Q)
  else if j < M.Q + (T + 1) + (2 * T + 1) then
    nextCellExpr M T n (j - (M.Q + (T + 1)))
  else if j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1) then
    nextWHeadExpr M T n (j - (M.Q + (T + 1) + (2 * T + 1)))
  else Expr.cf false

def stepVecExpr (M : Machine 1) (T n : Nat) : List Expr :=
  (List.range (regCount M.Q T)).map (stepAtExpr M T n)

/-! ### Semantic evaluation of the step gadget -/

theorem absStep_x {M : Machine 1} (A : AbsCfg M) : (absStep A).x = A.x := rfl

theorem absStep_st {M : Machine 1} (A : AbsCfg M) :
    (absStep A).st = (M.step A.st (fun _ => absRead A) (absCell A)).1 := rfl

theorem absStep_cells {M : Machine 1} (A : AbsCfg M) (p : Nat) :
    (absStep A).cells p
      = if p = A.wh then (M.step A.st (fun _ => absRead A) (absCell A)).2.1
        else A.cells p := rfl

theorem absStep_wh {M : Machine 1} (A : AbsCfg M) :
    (absStep A).wh = shiftHead A.wh (M.step A.st (fun _ => absRead A) (absCell A)).2.2.1 := rfl

theorem absStep_ipos {M : Machine 1} (A : AbsCfg M) :
    (absStep A).ipos
      = shiftHead A.ipos ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.2 0) := rfl

theorem nextState_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (q' : Fin M.Q) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextStateExpr M T n q').evalV σ (enc T A) = decide ((absStep A).st = q') := by
  unfold nextStateExpr
  rw [transMux_eval M T n A σ _ hσ hn hipos hwh]
  rw [absStep_st]
  rfl

theorem write_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (writeExpr M T n).evalV σ (enc T A)
      = (M.step A.st (fun _ => absRead A) (absCell A)).2.1 := by
  unfold writeExpr
  rw [transMux_eval M T n A σ _ hσ hn hipos hwh]
  rfl

theorem workDir_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (d : Dir) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (workDirExpr M T n d).evalV σ (enc T A)
      = decide ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.1 = d) := by
  unfold workDirExpr
  rw [transMux_eval M T n A σ _ hσ hn hipos hwh]
  rfl

theorem inputDir_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (d : Dir) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (inputDirExpr M T n d).evalV σ (enc T A)
      = decide ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.2 0 = d) := by
  unfold inputDirExpr
  rw [transMux_eval M T n A σ _ hσ hn hipos hwh]
  rfl

theorem targetExpr_eval (de : Dir → Expr) (σ : Nat → Bool) (v : List Bool)
    (p' h : Nat) (dir : Dir)
    (hde : ∀ d, (de d).evalV σ v = decide (dir = d)) :
    (targetExpr de p' h).evalV σ v = decide (shiftHead h dir = p') := by
  unfold targetExpr
  dsimp only [Expr.evalV]
  rw [hde Dir.N, hde Dir.R, hde Dir.L]
  cases dir <;> simp [shiftHead] <;> rfl

theorem nextCell_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p : Nat) (hp : p < 2 * T + 1) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextCellExpr M T n p).evalV σ (enc T A) = (absStep A).cells p := by
  unfold nextCellExpr
  rw [evalV_mux, enc_wheadBit M T A σ p hp, write_eval M T n A σ hσ hn hipos hwh,
      enc_cellBit M T A σ p hp, absStep_cells]
  by_cases h : p = A.wh <;> simp [h]

theorem nextWHead_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p' : Nat) (hp' : p' < 2 * T + 1) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextWHeadExpr M T n p').evalV σ (enc T A) = decide ((absStep A).wh = p') := by
  unfold nextWHeadExpr
  rw [selExpr_eval (2 * T + 1) (wheadBit M T)
        (fun h => targetExpr (workDirExpr M T n) p' h) σ (enc T A) A.wh hwh
        (fun i hi => enc_wheadBit M T A σ i hi)]
  rw [targetExpr_eval (workDirExpr M T n) σ (enc T A) p' A.wh
        (M.step A.st (fun _ => absRead A) (absCell A)).2.2.1
        (fun d => workDir_eval M T n A σ d hσ hn hipos hwh)]
  rw [absStep_wh]

theorem nextInHead_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (p' : Nat) (hp' : p' < T + 1) (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextInHeadExpr M T n p').evalV σ (enc T A) = decide ((absStep A).ipos = p') := by
  unfold nextInHeadExpr
  rw [selExpr_eval (T + 1) (inBit M T)
        (fun h => targetExpr (inputDirExpr M T n) p' h) σ (enc T A) A.ipos hipos
        (fun i hi => enc_inBit M T A σ i hi)]
  rw [targetExpr_eval (inputDirExpr M T n) σ (enc T A) p' A.ipos
        ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.2 0)
        (fun d => inputDir_eval M T n A σ d hσ hn hipos hwh)]
  rw [absStep_ipos]

theorem decide_fin_eq {N : Nat} (a : Fin N) (j : Nat) (hj : j < N) :
    decide (a = ⟨j, hj⟩) = decide (a.val = j) := by
  by_cases h : a = ⟨j, hj⟩
  · rw [h]; simp
  · have h2 : a.val ≠ j := fun hv => h (Fin.ext hv)
    simp [h, h2]

theorem stepAt_eval (M : Machine 1) (T n : Nat) (A : AbsCfg M) (σ : Nat → Bool)
    (hσ : σ = bitOf A.x) (hn : n = A.x.length)
    (hipos : A.ipos < T + 1) (hwh : A.wh < 2 * T + 1)
    (j : Nat) (hj : j < regCount M.Q T) :
    (stepAtExpr M T n j).evalV σ (enc T A) = encAt T (absStep A) j := by
  have hj' : j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1) := by
    simpa [regCount] using hj
  unfold stepAtExpr encAt
  by_cases h1 : j < M.Q
  · rw [dif_pos h1, if_pos h1]
    rw [nextState_eval M T n A σ ⟨j, h1⟩ hσ hn hipos hwh]
    exact decide_fin_eq (absStep A).st j h1
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2, if_pos h2]
      rw [nextInHead_eval M T n A σ (j - M.Q) (by omega) hσ hn hipos hwh]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (2 * T + 1)
      · rw [if_pos h3, if_pos h3]
        rw [nextCell_eval M T n A σ (j - (M.Q + (T + 1))) (by omega) hσ hn hipos hwh]
      · rw [if_neg h3, if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1)
        · rw [if_pos h4, if_pos h4]
          rw [nextWHead_eval M T n A σ
                (j - (M.Q + (T + 1) + (2 * T + 1))) (by omega) hσ hn hipos hwh]
        · rw [if_neg h4, if_neg h4]
          omega



/-! ## Emitting a whole layer, and the layered build -/

theorem evalListAux_eq_append_drop (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    Netlist.evalListAux gs vals σ
      = vals ++ (Netlist.evalListAux gs vals σ).drop vals.length := by
  have hp := Expr.evalListAux_prefix gs vals σ
  calc Netlist.evalListAux gs vals σ
      = (Netlist.evalListAux gs vals σ).take vals.length
          ++ (Netlist.evalListAux gs vals σ).drop vals.length :=
        (List.take_append_drop vals.length _).symm
    _ = vals ++ (Netlist.evalListAux gs vals σ).drop vals.length := by rw [hp]

/-- Emit a list of register expressions left to right at position `k`,
returning the gates and the absolute indices of the register values. -/
def emitAll : List Expr → List Nat → Nat → List Gate × List Nat
  | [], _, _ => ([], [])
  | e :: es, env, k =>
      let re := Expr.emitEnv e env k
      let rr := emitAll es env (k + re.1.length)
      (re.1 ++ rr.1, re.2 :: rr.2)

theorem emitAll_correct (es : List Expr) (env : List Nat) (k : Nat)
    (vals : List Bool) (σ : Nat → Bool)
    (hsub : ∀ e ∈ es, e.SubEnv env k) (hlen : vals.length = k) :
    ∀ (j r : Nat), (emitAll es env k).2[j]? = some r →
      ∃ e, es[j]? = some e ∧ r < k + (emitAll es env k).1.length ∧
        (Netlist.evalListAux (emitAll es env k).1 vals σ).getD r false
          = e.evalEnv σ vals env := by
  induction es generalizing k vals with
  | nil =>
      intro j r hr
      simp [emitAll] at hr
  | cons e es ih =>
      intro j r hr
      dsimp only [emitAll] at hr ⊢
      have hsube : e.SubEnv env k := hsub e (by simp)
      have hsubes : ∀ e' ∈ es, e'.SubEnv env (k + (Expr.emitEnv e env k).1.length) := by
        intro e' he'
        exact (hsub e' (by simp only [List.mem_cons]; exact Or.inr he')).mono (Nat.le_add_right k _)
      have hV1len : (Netlist.evalListAux (Expr.emitEnv e env k).1 vals σ).length
          = k + (Expr.emitEnv e env k).1.length := by
        rw [Netlist.evalListAux_length, hlen]
        omega
      cases j with
      | zero =>
          rw [List.getElem?_cons_zero] at hr
          have hEq : (Expr.emitEnv e env k).2 = r := by simpa using hr
          refine ⟨e, by simp, ?_, ?_⟩
          · rw [← hEq]; rw [List.length_append]
            exact Nat.lt_of_lt_of_le (Expr.emitEnv_index_lt e env k hsube)
              (Nat.add_le_add_left (Nat.le_add_right _ _) k)
          · rw [← hEq]
            rw [Netlist.evalListAux_append]
            have hval := Expr.emitEnv_eval e env k vals σ hsube hlen
            have hidx : (Expr.emitEnv e env k).2
                < (Netlist.evalListAux (Expr.emitEnv e env k).1 vals σ).length := by
              rw [hV1len]; exact Expr.emitEnv_index_lt e env k hsube
            rw [evalListAux_eq_append_drop (emitAll es env (k + (Expr.emitEnv e env k).1.length)).1
                  (Netlist.evalListAux (Expr.emitEnv e env k).1 vals σ) σ]
            rw [PVNP.getD_append_left hidx]
            exact hval
      | succ j' =>
          rw [List.getElem?_cons_succ] at hr
          obtain ⟨e', he', hbound, hval⟩ :=
            ih (k + (Expr.emitEnv e env k).1.length)
               (Netlist.evalListAux (Expr.emitEnv e env k).1 vals σ) hsubes
               (by rw [Netlist.evalListAux_length, hlen]; omega) j' r hr
          refine ⟨e', by simpa using he', ?_, ?_⟩
          · rw [List.length_append]
            exact Nat.lt_of_lt_of_le hbound (by omega)
          · rw [Netlist.evalListAux_append]
            rw [hval]
            refine Expr.evalEnv_ext (e := e')
              (vals₁ := vals) (vals₂ := Netlist.evalListAux (Expr.emitEnv e env k).1 vals σ) ?_ ?_
            · exact hlen.symm ▸ hsub e' (by
                have hm : e' ∈ es := List.mem_of_getElem? he'
                simp only [List.mem_cons]; exact Or.inr hm)
            · intro jj rr hrj hlt
              rw [evalListAux_eq_append_drop (Expr.emitEnv e env k).1 vals σ]
              exact PVNP.getD_append_left hlt


/-! ### Register-boundedness of the step gadget -/

theorem muxE_regsBelow {R : Nat} {s t e : Expr}
    (hs : s.RegsBelow R) (ht : t.RegsBelow R) (he : e.RegsBelow R) :
    (muxE s t e).RegsBelow R := by
  unfold muxE
  exact ⟨⟨hs, ht⟩, ⟨hs, he⟩⟩

theorem selExpr_regsBelow (n : Nat) (bits val : Nat → Expr) (R : Nat)
    (hb : ∀ i, i < n → (bits i).RegsBelow R)
    (hv : ∀ i, i < n → (val i).RegsBelow R) :
    (selExpr n bits val).RegsBelow R := by
  induction n with
  | zero => trivial
  | succ m ih =>
      show (muxE (bits m) (val m) (selExpr m bits val)).RegsBelow R
      exact muxE_regsBelow (hb m (by omega)) (hv m (by omega))
        (ih (fun i hi => hb i (by omega)) (fun i hi => hv i (by omega)))

theorem stateBit_regsBelow (M : Machine 1) (T : Nat) (q : Nat) (hq : q < M.Q) :
    (stateBit M q).RegsBelow (regCount M.Q T) := by
  show q < regCount M.Q T
  unfold regCount; omega

theorem inBit_regsBelow (M : Machine 1) (T : Nat) (p : Nat) (hp : p < T + 1) :
    (inBit M T p).RegsBelow (regCount M.Q T) := by
  show M.Q + p < regCount M.Q T
  unfold regCount; omega

theorem cellBit_regsBelow (M : Machine 1) (T : Nat) (p : Nat) (hp : p < 2 * T + 1) :
    (cellBit M T p).RegsBelow (regCount M.Q T) := by
  show M.Q + (T + 1) + p < regCount M.Q T
  unfold regCount; omega

theorem wheadBit_regsBelow (M : Machine 1) (T : Nat) (p : Nat) (hp : p < 2 * T + 1) :
    (wheadBit M T p).RegsBelow (regCount M.Q T) := by
  show M.Q + (T + 1) + (2 * T + 1) + p < regCount M.Q T
  unfold regCount; omega

theorem readNone_regsBelow (M : Machine 1) (T n : Nat) :
    (readNoneExpr M T n).RegsBelow (regCount M.Q T) := by
  unfold readNoneExpr
  apply selExpr_regsBelow
  · intro i hi; exact inBit_regsBelow M T i hi
  · intro i hi; trivial

theorem readTrue_regsBelow (M : Machine 1) (T n : Nat) :
    (readTrueExpr M T n).RegsBelow (regCount M.Q T) := by
  unfold readTrueExpr
  apply selExpr_regsBelow
  · intro i hi; exact inBit_regsBelow M T i hi
  · intro i hi; by_cases h : i < n <;> simp [h, Expr.RegsBelow]

theorem cellAtHead_regsBelow (M : Machine 1) (T : Nat) :
    (cellAtHeadExpr M T).RegsBelow (regCount M.Q T) := by
  unfold cellAtHeadExpr
  apply selExpr_regsBelow
  · intro i hi; exact wheadBit_regsBelow M T i hi
  · intro i hi; exact cellBit_regsBelow M T i hi

theorem readMux_regsBelow (M : Machine 1) (T n : Nat) (f : Option Bool → Expr)
    (hf : ∀ x, (f x).RegsBelow (regCount M.Q T)) :
    (readMux M T n f).RegsBelow (regCount M.Q T) := by
  unfold readMux
  exact muxE_regsBelow (readNone_regsBelow M T n) (hf none)
    (muxE_regsBelow (readTrue_regsBelow M T n) (hf (some true)) (hf (some false)))

theorem cellMux_regsBelow (M : Machine 1) (T : Nat) (f : Bool → Expr)
    (hf : ∀ b, (f b).RegsBelow (regCount M.Q T)) :
    (cellMux M T f).RegsBelow (regCount M.Q T) := by
  unfold cellMux
  exact muxE_regsBelow (cellAtHead_regsBelow M T) (hf true) (hf false)

theorem transMux_regsBelow (M : Machine 1) (T n : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Bool → Expr)
    (hmk : ∀ q r w, (mk q r w).RegsBelow (regCount M.Q T)) :
    (transMux M T n mk).RegsBelow (regCount M.Q T) := by
  unfold transMux
  apply selExpr_regsBelow
  · intro i hi; exact stateBit_regsBelow M T i hi
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]
      apply readMux_regsBelow
      intro r
      apply cellMux_regsBelow
      intro w
      exact hmk ⟨i, hq⟩ r w
    · rw [dif_neg hq]; trivial

theorem targetExpr_regsBelow (M : Machine 1) (T : Nat) (de : Dir → Expr) (p' h : Nat)
    (hde : ∀ d, (de d).RegsBelow (regCount M.Q T)) :
    (targetExpr de p' h).RegsBelow (regCount M.Q T) := by
  unfold targetExpr
  exact ⟨⟨trivial, hde Dir.N⟩,
    ⟨⟨trivial, hde Dir.R⟩, ⟨trivial, hde Dir.L⟩⟩⟩

theorem nextState_regsBelow (M : Machine 1) (T n : Nat) (q' : Fin M.Q) :
    (nextStateExpr M T n q').RegsBelow (regCount M.Q T) := by
  unfold nextStateExpr
  exact transMux_regsBelow M T n _ (fun q r w => trivial)

theorem write_regsBelow (M : Machine 1) (T n : Nat) :
    (writeExpr M T n).RegsBelow (regCount M.Q T) := by
  unfold writeExpr
  exact transMux_regsBelow M T n _ (fun q r w => trivial)

theorem workDir_regsBelow (M : Machine 1) (T n : Nat) (d : Dir) :
    (workDirExpr M T n d).RegsBelow (regCount M.Q T) := by
  unfold workDirExpr
  exact transMux_regsBelow M T n _ (fun q r w => trivial)

theorem inputDir_regsBelow (M : Machine 1) (T n : Nat) (d : Dir) :
    (inputDirExpr M T n d).RegsBelow (regCount M.Q T) := by
  unfold inputDirExpr
  exact transMux_regsBelow M T n _ (fun q r w => trivial)

theorem nextCell_regsBelow (M : Machine 1) (T n : Nat) (p : Nat) (hp : p < 2 * T + 1) :
    (nextCellExpr M T n p).RegsBelow (regCount M.Q T) := by
  unfold nextCellExpr
  exact muxE_regsBelow (wheadBit_regsBelow M T p hp) (write_regsBelow M T n)
    (cellBit_regsBelow M T p hp)

theorem nextWHead_regsBelow (M : Machine 1) (T n : Nat) (p' : Nat) (hp' : p' < 2 * T + 1) :
    (nextWHeadExpr M T n p').RegsBelow (regCount M.Q T) := by
  unfold nextWHeadExpr
  apply selExpr_regsBelow
  · intro i hi; exact wheadBit_regsBelow M T i hi
  · intro i hi
    exact targetExpr_regsBelow M T (workDirExpr M T n) p' i (fun d => workDir_regsBelow M T n d)

theorem nextInHead_regsBelow (M : Machine 1) (T n : Nat) (p' : Nat) (hp' : p' < T + 1) :
    (nextInHeadExpr M T n p').RegsBelow (regCount M.Q T) := by
  unfold nextInHeadExpr
  apply selExpr_regsBelow
  · intro i hi; exact inBit_regsBelow M T i hi
  · intro i hi
    exact targetExpr_regsBelow M T (inputDirExpr M T n) p' i (fun d => inputDir_regsBelow M T n d)

theorem stepAt_regsBelow (M : Machine 1) (T n : Nat) (j : Nat)
    (hj : j < regCount M.Q T) :
    (stepAtExpr M T n j).RegsBelow (regCount M.Q T) := by
  unfold stepAtExpr
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]; exact nextState_regsBelow M T n ⟨j, h1⟩
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]; exact nextInHead_regsBelow M T n (j - M.Q) (by omega)
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (2 * T + 1)
      · rw [if_pos h3]
        exact nextCell_regsBelow M T n (j - (M.Q + (T + 1))) (by omega)
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1)
        · rw [if_pos h4]
          exact nextWHead_regsBelow M T n (j - (M.Q + (T + 1) + (2 * T + 1))) (by omega)
        · rw [if_neg h4]; trivial

theorem stepVec_regsBelow (M : Machine 1) (T n : Nat) :
    ∀ e ∈ stepVecExpr M T n, e.RegsBelow (regCount M.Q T) := by
  intro e he
  unfold stepVecExpr at he
  rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
  exact stepAt_regsBelow M T n j (List.mem_range.mp hj)



/-! ### Layered construction and the simulation invariant -/

theorem emitAll_length (es : List Expr) (env : List Nat) (k : Nat) :
    (emitAll es env k).2.length = es.length := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      dsimp only [emitAll]
      simp only [List.length_cons]
      rw [ih]

theorem stepVecExpr_length (M : Machine 1) (T n : Nat) :
    (stepVecExpr M T n).length = regCount M.Q T := by
  simp [stepVecExpr]

theorem enc_length (M : Machine 1) (T : Nat) (A : AbsCfg M) :
    (enc T A).length = regCount M.Q T := by
  simp [enc]

theorem stepVec_get (M : Machine 1) (T n : Nat) (j : Nat) (hj : j < regCount M.Q T) :
    (stepVecExpr M T n)[j]? = some (stepAtExpr M T n j) := by
  unfold stepVecExpr
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

theorem stepVec_subEnv (M : Machine 1) (T n : Nat) (env : List Nat) (k : Nat)
    (henvok : ∀ j, j < regCount M.Q T → ∃ r, env[j]? = some r ∧ r < k) :
    ∀ e ∈ stepVecExpr M T n, e.SubEnv env k := by
  intro e he
  exact Expr.regsBelow_subEnv (stepVec_regsBelow M T n e he) henvok

def buildLayers (M : Machine 1) (T n : Nat) : Nat → Nat → List Nat → List Gate × List Nat
  | 0, _, env => ([], env)
  | fuel + 1, k, env =>
      let re := emitAll (stepVecExpr M T n) env k
      let rr := buildLayers M T n fuel (k + re.1.length) re.2
      (re.1 ++ rr.1, rr.2)

theorem buildLayers_correct (M : Machine 1) (T n : Nat) (σ : Nat → Bool) (x : BinStr)
    (hσ : σ = bitOf x) (hn : n = x.length)
    (fuel k : Nat) (env : List Nat) (gatesSoFar : List Gate) (A : AbsCfg M)
    (hAx : A.x = x) (hlen : gatesSoFar.length = k)
    (henvlen : env.length = regCount M.Q T)
    (henvok : ∀ j, j < regCount M.Q T → ∃ r, env[j]? = some r ∧ r < k)
    (hval : ∀ j, j < regCount M.Q T →
        (Netlist.evalListAux gatesSoFar [] σ).getD (env.getD j 0) false
          = (enc T A).getD j false)
    (hfuel : fuel ≤ T)
    (hipos : A.ipos ≤ T - fuel) (hwh : A.wh ≤ 2 * T - fuel) :
    ∀ j, j < regCount M.Q T →
      ∃ r, (buildLayers M T n fuel k env).2[j]? = some r ∧
        r < k + (buildLayers M T n fuel k env).1.length ∧
        (Netlist.evalListAux (gatesSoFar ++ (buildLayers M T n fuel k env).1) [] σ).getD r false
          = (enc T (absRun fuel A)).getD j false := by
  induction fuel generalizing k env gatesSoFar A with
  | zero =>
      intro j hj
      have hR : regCount M.Q T = env.length := by rw [henvlen]
      have hjenv : j < env.length := by rw [← hR]; exact hj
      refine ⟨env[j], ?_, ?_, ?_⟩
      · show env[j]? = some env[j]
        exact List.getElem?_eq_getElem hjenv
      · obtain ⟨r0, hr0, hk0⟩ := henvok j hj
        rw [List.getElem?_eq_getElem hjenv] at hr0
        injection hr0 with heq
        rw [heq]; exact hk0
      · rw [show buildLayers M T n 0 k env = ([], env) from rfl, List.append_nil]
        have hgd : env.getD j 0 = env[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjenv]; rfl
        rw [← hgd]
        exact hval j hj
  | succ fuel ih =>
      intro j hj
      let re := emitAll (stepVecExpr M T n) env k
      let kL := k + re.1.length
      let rr := buildLayers M T n fuel kL re.2
      have hre : emitAll (stepVecExpr M T n) env k = re := rfl
      have hrr : buildLayers M T n fuel kL re.2 = rr := rfl
      have hR : regCount M.Q T = re.2.length := by
        rw [← hre, emitAll_length, stepVecExpr_length]
      have hrelen : re.2.length = regCount M.Q T := by rw [hR]
      have hjL : j < re.2.length := by rw [hrelen]; exact hj
      have hout : re.2[j]? = some re.2[j] := List.getElem?_eq_getElem hjL
      -- one-layer correctness
      have hlenV : (Netlist.evalListAux gatesSoFar [] σ).length = k := by
        simp [Netlist.evalListAux_length, hlen]
      obtain ⟨e, he, _hbound, hvalE⟩ :=
        emitAll_correct (stepVecExpr M T n) env k (Netlist.evalListAux gatesSoFar [] σ) σ
          (stepVec_subEnv M T n env k henvok) hlenV j re.2[j] hout
      have hget := stepVec_get M T n j hj
      have heEq : e = stepAtExpr M T n j := by
        rw [hget] at he; injection he with hh; exact hh.symm
      have hregs : (stepAtExpr M T n j).RegsBelow (regCount M.Q T) :=
        stepAt_regsBelow M T n j hj
      have hcons : ∀ i, i < (enc T A).length →
          (Netlist.evalListAux gatesSoFar [] σ).getD (env.getD i 0) false
            = (enc T A).getD i false := by
        intro i hi; rw [enc_length] at hi; exact hval i hi
      have hstepv : ∀ i, i < regCount M.Q T →
          (stepAtExpr M T n i).evalV σ (enc T A)
            = (enc T (absStep A)).getD i false := by
        intro i hi
        rw [stepAt_eval M T n A σ (by rw [hAx]; exact hσ) (by rw [hAx]; exact hn)
              (by omega) (by omega) i hi]
        exact (enc_getD T (absStep A) i hi).symm
      -- the new invariant values
      have hvalL : ∀ i, i < regCount M.Q T →
          (Netlist.evalListAux (gatesSoFar ++ re.1) [] σ).getD (re.2.getD i 0) false
            = (enc T (absStep A)).getD i false := by
        intro i hi
        have hiL : i < re.2.length := by rw [hrelen]; exact hi
        have houti : re.2[i]? = some re.2[i] := List.getElem?_eq_getElem hiL
        obtain ⟨e', he', _hb', hv'⟩ :=
          emitAll_correct (stepVecExpr M T n) env k (Netlist.evalListAux gatesSoFar [] σ) σ
            (stepVec_subEnv M T n env k henvok) hlenV i re.2[i] houti
        have hget' := stepVec_get M T n i hi
        have he'eq : e' = stepAtExpr M T n i := by
          rw [hget'] at he'; injection he' with hh; exact hh.symm
        rw [Netlist.evalListAux_append]
        have hgdi : re.2.getD i 0 = re.2[i] := by
          rw [List.getD_eq_getElem?_getD, houti]; rfl
        rw [hgdi, hv', he'eq]
        rw [Expr.evalEnv_eq_evalV (e := stepAtExpr M T n i) (v := enc T A)
              (enc_length M T A ▸ stepAt_regsBelow M T n i hi)
              (by intro ii hii; rw [enc_length] at hii; exact hval ii hii)]
        exact hstepv i hi
      -- the recursive call satisfies its hypotheses
      have hlenL : (gatesSoFar ++ re.1).length = kL := by
        rw [List.length_append, hlen]
      have henvokL : ∀ i, i < regCount M.Q T →
          ∃ r, re.2[i]? = some r ∧ r < kL := by
        intro i hi
        have hiL : i < re.2.length := by rw [hrelen]; exact hi
        obtain ⟨e', he', hb', _hv'⟩ :=
          emitAll_correct (stepVecExpr M T n) env k (Netlist.evalListAux gatesSoFar [] σ) σ
            (stepVec_subEnv M T n env k henvok) hlenV i re.2[i]
            (List.getElem?_eq_getElem hiL)
        exact ⟨re.2[i], List.getElem?_eq_getElem hiL, hb'⟩
      have hfuel' : fuel ≤ T := by omega
      have hipos' : (absStep A).ipos ≤ T - fuel := by
        have := hipos
        have hstep : (absStep A).ipos
            = shiftHead A.ipos ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.2 0) :=
          absStep_ipos A
        rw [hstep]
        cases ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.2 0) <;>
          simp [shiftHead] <;> omega
      have hwh' : (absStep A).wh ≤ 2 * T - fuel := by
        have := hwh
        have hstep : (absStep A).wh
            = shiftHead A.wh ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.1) :=
          absStep_wh A
        rw [hstep]
        cases ((M.step A.st (fun _ => absRead A) (absCell A)).2.2.1) <;>
          simp [shiftHead] <;> omega
      have hAx' : (absStep A).x = x := by rw [absStep_x, hAx]
      obtain ⟨r, hrout, hrbound, hrval⟩ :=
        ih kL re.2 (gatesSoFar ++ re.1) (absStep A) hAx' hlenL hrelen henvokL hvalL hfuel'
          hipos' hwh' j hj
      have hbuild : buildLayers M T n (fuel + 1) k env = (re.1 ++ rr.1, rr.2) := rfl
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [hbuild]; exact hrout
      · rw [hbuild, List.length_append]
        have he : k + (re.1.length + rr.1.length) = kL + rr.1.length := by
          rw [show kL = k + re.1.length from rfl]; omega
        rw [he]; exact hrbound
      · rw [hbuild]
        rw [show gatesSoFar ++ (re.1 ++ rr.1) = (gatesSoFar ++ re.1) ++ rr.1 from
          (List.append_assoc _ _ _).symm]
        rw [show absRun (fuel + 1) A = absRun fuel (absStep A) from rfl]
        exact hrval



/-! ### The initial layer and the whole netlist -/

theorem evalListAux_consts (bs : List Bool) (vals : List Bool) (σ : Nat → Bool) :
    Netlist.evalListAux (bs.map Gate.const) vals σ = vals ++ bs := by
  induction bs generalizing vals with
  | nil => simp [Netlist.evalListAux]
  | cons b bs ih =>
      simp only [List.map_cons, Netlist.evalListAux, Gate.eval]
      rw [ih (vals ++ [b])]
      simp

theorem evalList_consts (bs : List Bool) (σ : Nat → Bool) :
    Netlist.evalList (bs.map Gate.const) σ = bs := by
  unfold Netlist.evalList
  rw [evalListAux_consts]; simp

theorem encAt_startAbs_irrel (M : Machine 1) (T j : Nat) (x : BinStr) :
    encAt T (startAbs M [] T) j = encAt T (startAbs M x T) j := rfl

def initGates (M : Machine 1) (T : Nat) : List Gate :=
  (List.range (regCount M.Q T)).map (fun j => Gate.const (encAt T (startAbs M [] T) j))

def initOuts (M : Machine 1) (T : Nat) : List Nat := List.range (regCount M.Q T)

theorem initGates_length (M : Machine 1) (T : Nat) :
    (initGates M T).length = regCount M.Q T := by
  simp [initGates]

theorem initOuts_length (M : Machine 1) (T : Nat) :
    (initOuts M T).length = regCount M.Q T := by
  simp [initOuts]

theorem sumNat_ones (l : List Nat) : sumNat (l.map (fun _ => 1)) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.map_cons, sumNat, ih]; omega

theorem init_eval (M : Machine 1) (T : Nat) (x : BinStr) (σ : Nat → Bool) :
    Netlist.evalList (initGates M T) σ = enc T (startAbs M x T) := by
  unfold initGates enc
  rw [show (List.range (regCount M.Q T)).map
        (fun j => Gate.const (encAt T (startAbs M [] T) j))
      = List.map Gate.const ((List.range (regCount M.Q T)).map (encAt T (startAbs M [] T)))
      from (List.map_map (g := Gate.const) (f := fun j => encAt T (startAbs M [] T) j)
              (l := List.range (regCount M.Q T))).symm]
  rw [evalList_consts]
  apply List.map_congr_left
  intro j hj
  exact encAt_startAbs_irrel M T j x

/-- Whole layered gate list and final register indices. -/
def buildAll (M : Machine 1) (T n : Nat) : List Gate × List Nat :=
  buildLayers M T n T (regCount M.Q T) (initOuts M T)

def acceptExpr (M : Machine 1) (T : Nat) : Expr :=
  selExpr M.Q (stateBit M)
    (fun q => if hq : q < M.Q then Expr.cf (M.accept ⟨q, hq⟩) else Expr.cf false)

def acceptGates (M : Machine 1) (T n : Nat) : List Gate :=
  Expr.emitEnv (acceptExpr M T) (buildAll M T n).2
    (regCount M.Q T + (buildAll M T n).1.length) |>.1

def tapeNetlist (M : Machine 1) (T n : Nat) : Netlist :=
  ⟨initGates M T ++ (buildAll M T n).1 ++ acceptGates M T n⟩

theorem buildAll_hyp_init (M : Machine 1) (T n : Nat) (x : BinStr) (σ : Nat → Bool)
    (hσ : σ = bitOf x) (hn : n = x.length) :
    ∀ j, j < regCount M.Q T →
      ∃ r, (initOuts M T)[j]? = some r ∧ r < regCount M.Q T := by
  intro j hj
  refine ⟨j, ?_, hj⟩
  unfold initOuts
  exact List.getElem?_range hj

theorem buildAll_hyp_val (M : Machine 1) (T n : Nat) (x : BinStr) (σ : Nat → Bool)
    (hσ : σ = bitOf x) (hn : n = x.length) :
    ∀ j, j < regCount M.Q T →
      (Netlist.evalListAux (initGates M T) [] σ).getD ((initOuts M T).getD j 0) false
        = (enc T (startAbs M x T)).getD j false := by
  intro j hj
  have hgd : (initOuts M T).getD j 0 = j := by
    unfold initOuts
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
  rw [hgd]
  show (Netlist.evalListAux (initGates M T) [] σ).getD j false = (enc T (startAbs M x T)).getD j false
  have hv : Netlist.evalListAux (initGates M T) [] σ = enc T (startAbs M x T) := init_eval M T x σ
  rw [hv]

theorem buildAll_correct (M : Machine 1) (T n : Nat) (x : BinStr) (σ : Nat → Bool)
    (hσ : σ = bitOf x) (hn : n = x.length) :
    ∀ j, j < regCount M.Q T →
      ∃ r, (buildAll M T n).2[j]? = some r ∧
        r < regCount M.Q T + (buildAll M T n).1.length ∧
        (Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] σ).getD r false
          = (enc T (absRun T (startAbs M x T))).getD j false := by
  unfold buildAll
  apply buildLayers_correct M T n σ x hσ hn T (regCount M.Q T) (initOuts M T)
    (initGates M T) (startAbs M x T)
  · rfl
  · exact initGates_length M T
  · exact initOuts_length M T
  · exact buildAll_hyp_init M T n x σ hσ hn
  · exact buildAll_hyp_val M T n x σ hσ hn
  · exact Nat.le_refl T
  · show (startAbs M x T).ipos ≤ T - T
    simp only [startAbs]; omega
  · show (startAbs M x T).wh ≤ 2 * T - T
    simp only [startAbs]; omega

theorem acceptExpr_regsBelow (M : Machine 1) (T : Nat) :
    (acceptExpr M T).RegsBelow (regCount M.Q T) := by
  unfold acceptExpr
  apply selExpr_regsBelow
  · intro i hi; exact stateBit_regsBelow M T i hi
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]; trivial
    · rw [dif_neg hq]; trivial

theorem acceptExpr_eval (M : Machine 1) (T n : Nat) (x : BinStr) (σ : Nat → Bool)
    (hσ : σ = bitOf x) (hn : n = x.length) :
    (acceptExpr M T).evalEnv σ
        (Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] σ)
        (buildAll M T n).2
      = M.accept (absRun T (startAbs M x T)).st := by
  rw [Expr.evalEnv_eq_evalV (e := acceptExpr M T) (v := enc T (absRun T (startAbs M x T)))
        (enc_length M T (absRun T (startAbs M x T)) ▸ acceptExpr_regsBelow M T) ?_]
  · unfold acceptExpr
    have hb : ∀ i, i < M.Q →
        (stateBit M i).evalV σ (enc T (absRun T (startAbs M x T)))
          = decide (i = (absRun T (startAbs M x T)).st.val) := by
      intro i hi
      rw [enc_stateBit M T (absRun T (startAbs M x T)) σ i hi]
    rw [selExpr_eval M.Q (stateBit M) _ σ (enc T (absRun T (startAbs M x T)))
          (absRun T (startAbs M x T)).st.val (absRun T (startAbs M x T)).st.isLt hb]
    rw [dif_pos (absRun T (startAbs M x T)).st.isLt]
    rfl
  · intro j hj
    rw [enc_length] at hj
    obtain ⟨r, hout, _hbound, hvalr⟩ := buildAll_correct M T n x σ hσ hn j hj
    have hgd : (buildAll M T n).2.getD j 0 = r := by
      rw [List.getD_eq_getElem?_getD, hout]; rfl
    rw [hgd]
    exact hvalr

theorem emitEnv_or_index (a b : Expr) (env : List Nat) (k : Nat) :
    (Expr.emitEnv (Expr.or a b) env k).2 + 1
      = k + (Expr.emitEnv (Expr.or a b) env k).1.length := by
  dsimp only [Expr.emitEnv]
  simp only [List.length_append, List.length_singleton]
  omega

theorem selExpr_emitEnv_index (n : Nat) (bits val : Nat → Expr) (env : List Nat) (k : Nat)
    (hn : 0 < n) :
    (Expr.emitEnv (selExpr n bits val) env k).2 + 1
      = k + (Expr.emitEnv (selExpr n bits val) env k).1.length := by
  cases n with
  | zero => omega
  | succ m =>
      show (Expr.emitEnv (muxE (bits m) (val m) (selExpr m bits val)) env k).2 + 1
          = k + (Expr.emitEnv (muxE (bits m) (val m) (selExpr m bits val)) env k).1.length
      unfold muxE
      exact emitEnv_or_index _ _ env k

theorem tapeNetlist_eval (M : Machine 1) (T n : Nat) (x : BinStr)
    (hn : n = x.length) :
    (tapeNetlist M T n).eval (bitOf x)
      = M.accept (absRun T (startAbs M x T)).st := by
  have hQ : 0 < M.Q := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  have hlenV : (Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] (bitOf x)).length
      = regCount M.Q T + (buildAll M T n).1.length := by
    rw [Netlist.evalListAux_length]
    simp [initGates_length]
  have hsub : (acceptExpr M T).SubEnv (buildAll M T n).2
      (regCount M.Q T + (buildAll M T n).1.length) := by
    refine Expr.regsBelow_subEnv (acceptExpr_regsBelow M T) ?_
    intro j hj
    obtain ⟨r, hr, hb, _⟩ := buildAll_correct M T n x (bitOf x) rfl hn j hj
    exact ⟨r, hr, hb⟩
  have hroot : (Expr.emitEnv (acceptExpr M T) (buildAll M T n).2
        (regCount M.Q T + (buildAll M T n).1.length)).2 + 1
      = (regCount M.Q T + (buildAll M T n).1.length)
        + (Expr.emitEnv (acceptExpr M T) (buildAll M T n).2
            (regCount M.Q T + (buildAll M T n).1.length)).1.length := by
    unfold acceptExpr
    exact selExpr_emitEnv_index M.Q (stateBit M) _ _ _ hQ
  have hidx : (initGates M T ++ ((buildAll M T n).1 ++ acceptGates M T n)).length - 1
      = (Expr.emitEnv (acceptExpr M T) (buildAll M T n).2
          (regCount M.Q T + (buildAll M T n).1.length)).2 := by
    unfold acceptGates
    rw [List.length_append, List.length_append, initGates_length]
    omega
  have hcomb : Netlist.evalListAux (buildAll M T n).1
        (Netlist.evalList (initGates M T) (bitOf x)) (bitOf x)
      = Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] (bitOf x) := by
    rw [Netlist.evalListAux_append]
    rfl
  have haccval := Expr.emitEnv_eval (acceptExpr M T) (buildAll M T n).2
      (regCount M.Q T + (buildAll M T n).1.length)
      (Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] (bitOf x)) (bitOf x)
      hsub hlenV
  unfold tapeNetlist
  rw [Netlist.eval]
  rw [show initGates M T ++ (buildAll M T n).1 ++ acceptGates M T n
        = initGates M T ++ ((buildAll M T n).1 ++ acceptGates M T n) from
      (List.append_assoc _ _ _)]
  rw [Netlist.evalList_append]
  rw [Netlist.evalListAux_append]
  dsimp only []
  rw [hcomb, hidx]
  show (Netlist.evalListAux (acceptGates M T n)
      (Netlist.evalListAux (initGates M T ++ (buildAll M T n).1) [] (bitOf x)) (bitOf x)).getD
      (Expr.emitEnv (acceptExpr M T) (buildAll M T n).2
        (regCount M.Q T + (buildAll M T n).1.length)).2 false
    = M.accept (absRun T (startAbs M x T)).st
  unfold acceptGates
  rw [haccval]
  exact acceptExpr_eval M T n x (bitOf x) rfl hn


/-! ### Well-formedness and input-boundedness of the whole netlist -/

theorem emitAll_wellFormed (es : List Expr) (env : List Nat) (k : Nat)
    (hsub : ∀ e ∈ es, e.SubEnv env k) :
    Netlist.WellFormedFrom k (emitAll es env k).1 := by
  induction es generalizing k with
  | nil => trivial
  | cons e es ih =>
      dsimp only [emitAll]
      have hsube : e.SubEnv env k := hsub e (by simp)
      have hsubes : ∀ e' ∈ es, e'.SubEnv env (k + (Expr.emitEnv e env k).1.length) := by
        intro e' he'
        exact (hsub e' (by simp [he'])).mono (Nat.le_add_right k _)
      rw [Netlist.wellFormedFrom_append]
      exact ⟨Expr.emitEnv_wellFormed e env k hsube,
        ih (k + (Expr.emitEnv e env k).1.length) hsubes⟩

theorem emitAll_inputsBelow (es : List Expr) (env : List Nat) (k b : Nat)
    (hinp : ∀ e ∈ es, ∀ i, e.HasInp i → i < b) :
    ∀ g ∈ (emitAll es env k).1, g.inputsBelow b := by
  induction es generalizing k with
  | nil => intro g hg; simp [emitAll] at hg
  | cons e es ih =>
      intro g hg
      dsimp only [emitAll] at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact Expr.emitEnv_inputsBelow e env k b (hinp e (by simp)) g hg
      · exact ih (k + (Expr.emitEnv e env k).1.length)
          (fun e' he' i hi => hinp e' (by simp [he']) i hi) g hg

theorem buildLayers_wellFormed (M : Machine 1) (T n : Nat) :
    ∀ (fuel k : Nat) (env : List Nat),
      (∀ j, j < regCount M.Q T → ∃ r, env[j]? = some r ∧ r < k) →
      Netlist.WellFormedFrom k (buildLayers M T n fuel k env).1 := by
  intro fuel
  induction fuel with
  | zero => intro k env henvok; trivial
  | succ fuel ih =>
      intro k env henvok
      dsimp only [buildLayers]
      have hsub : ∀ e ∈ stepVecExpr M T n, e.SubEnv env k :=
        stepVec_subEnv M T n env k henvok
      have hwf : Netlist.WellFormedFrom k (emitAll (stepVecExpr M T n) env k).1 :=
        emitAll_wellFormed _ _ _ hsub
      have henvok' : ∀ j, j < regCount M.Q T →
          ∃ r, (emitAll (stepVecExpr M T n) env k).2[j]? = some r
            ∧ r < k + (emitAll (stepVecExpr M T n) env k).1.length := by
        intro j hj
        have hrelen : (emitAll (stepVecExpr M T n) env k).2.length = regCount M.Q T := by
          rw [emitAll_length, stepVecExpr_length]
        have houti : (emitAll (stepVecExpr M T n) env k).2[j]? = some (emitAll (stepVecExpr M T n) env k).2[j] :=
          List.getElem?_eq_getElem (by rw [hrelen]; exact hj)
        obtain ⟨e, he, hb, _⟩ := emitAll_correct (stepVecExpr M T n) env k
          (List.replicate k false) (fun _ => false) hsub
          (by simp) j (emitAll (stepVecExpr M T n) env k).2[j] houti
        exact ⟨_, houti, hb⟩
      rw [Netlist.wellFormedFrom_append]
      exact ⟨hwf, ih (k + (emitAll (stepVecExpr M T n) env k).1.length)
        (emitAll (stepVecExpr M T n) env k).2 henvok'⟩

theorem buildAll_wellFormed (M : Machine 1) (T n : Nat) :
    Netlist.WellFormedFrom (regCount M.Q T) (buildAll M T n).1 := by
  unfold buildAll
  exact buildLayers_wellFormed M T n T (regCount M.Q T) (initOuts M T)
    (fun j hj => ⟨j, by unfold initOuts; exact List.getElem?_range hj, hj⟩)



theorem constGates_wellFormed (bs : List Bool) (k : Nat) :
    Netlist.WellFormedFrom k (bs.map Gate.const) := by
  induction bs generalizing k with
  | nil => trivial
  | cons b bs ih =>
      simp only [List.map_cons, Netlist.WellFormedFrom, Gate.WellFormedAt]
      exact ⟨trivial, ih (k + 1)⟩

theorem initGates_wellFormed (M : Machine 1) (T : Nat) :
    Netlist.WellFormedFrom 0 (initGates M T) := by
  unfold initGates
  rw [show (List.range (regCount M.Q T)).map
        (fun j => Gate.const (encAt T (startAbs M [] T) j))
      = List.map Gate.const ((List.range (regCount M.Q T)).map (encAt T (startAbs M [] T)))
      from (List.map_map (g := Gate.const) (f := fun j => encAt T (startAbs M [] T) j)
              (l := List.range (regCount M.Q T))).symm]
  exact constGates_wellFormed _ _

theorem buildAll_envok (M : Machine 1) (T n : Nat) :
    ∀ j, j < regCount M.Q T →
      ∃ r, (buildAll M T n).2[j]? = some r
        ∧ r < regCount M.Q T + (buildAll M T n).1.length := by
  intro j hj
  obtain ⟨r, hr, hb, _⟩ := buildAll_correct M T n (List.replicate n false)
      (bitOf (List.replicate n false)) rfl (by simp) j hj
  exact ⟨r, hr, hb⟩

theorem tapeNetlist_wellFormed (M : Machine 1) (T n : Nat) :
    (tapeNetlist M T n).WellFormed := by
  unfold tapeNetlist Netlist.WellFormed
  rw [show initGates M T ++ (buildAll M T n).1 ++ acceptGates M T n
        = initGates M T ++ ((buildAll M T n).1 ++ acceptGates M T n) from
      (List.append_assoc _ _ _)]
  rw [Netlist.wellFormedFrom_append]
  refine ⟨initGates_wellFormed M T, ?_⟩
  rw [Netlist.wellFormedFrom_append]
  simp only [initGates_length, Nat.zero_add]
  have hsub : (acceptExpr M T).SubEnv (buildAll M T n).2
      (regCount M.Q T + (buildAll M T n).1.length) :=
    Expr.regsBelow_subEnv (acceptExpr_regsBelow M T) (buildAll_envok M T n)
  refine ⟨buildAll_wellFormed M T n, ?_⟩
  show Netlist.WellFormedFrom (regCount M.Q T + (buildAll M T n).1.length) (acceptGates M T n)
  exact Expr.emitEnv_wellFormed (acceptExpr M T) (buildAll M T n).2
    (regCount M.Q T + (buildAll M T n).1.length) hsub


/-! ### Multi-step decode and padded/blank equivalence -/

theorem shiftHead_le (h : Nat) (d : Dir) : shiftHead h d ≤ h + 1 := by
  cases d <;> simp [shiftHead] <;> omega

theorem shiftHead_ge (h : Nat) (d : Dir) : h - 1 ≤ shiftHead h d := by
  cases d <;> simp [shiftHead] <;> omega

theorem absRun_succ (M : Machine 1) : ∀ (n : Nat) (A : AbsCfg M),
    absRun (n + 1) A = absStep (absRun n A) := by
  intro n
  induction n with
  | zero => intro A; rfl
  | succ n ih =>
      intro A
      show absRun (n + 1) (absStep A) = absStep (absRun (n + 1) A)
      rw [ih (absStep A)]
      rfl

theorem absRun_ipos_le (M : Machine 1) (T : Nat) (x : BinStr) :
    ∀ s, (absRun s (startAbs M x T)).ipos ≤ s := by
  intro s
  induction s with
  | zero => simp [absRun, startAbs]
  | succ n ih =>
      rw [absRun_succ, absStep_ipos]
      have := shiftHead_le (absRun n (startAbs M x T)).ipos
        ((M.step (absRun n (startAbs M x T)).st (fun _ => absRead (absRun n (startAbs M x T)))
          (absCell (absRun n (startAbs M x T)))).2.2.2 0)
      omega

theorem absRun_wh_le (M : Machine 1) (T : Nat) (x : BinStr) :
    ∀ s, (absRun s (startAbs M x T)).wh ≤ T + s := by
  intro s
  induction s with
  | zero => simp [absRun, startAbs]
  | succ n ih =>
      rw [absRun_succ, absStep_wh]
      have := shiftHead_le (absRun n (startAbs M x T)).wh
        ((M.step (absRun n (startAbs M x T)).st (fun _ => absRead (absRun n (startAbs M x T)))
          (absCell (absRun n (startAbs M x T)))).2.2.1)
      omega

theorem absRun_wh_ge (M : Machine 1) (T : Nat) (x : BinStr) :
    ∀ s, s ≤ T → T - s ≤ (absRun s (startAbs M x T)).wh := by
  intro s
  induction s with
  | zero => intro _; simp [absRun, startAbs]
  | succ n ih =>
      intro hs
      rw [absRun_succ, absStep_wh]
      have hge := shiftHead_ge (absRun n (startAbs M x T)).wh
        ((M.step (absRun n (startAbs M x T)).st (fun _ => absRead (absRun n (startAbs M x T)))
          (absCell (absRun n (startAbs M x T)))).2.2.1)
      have hih := ih (by omega)
      omega

theorem toConfig_absRun (M : Machine 1) (T : Nat) (x : BinStr) :
    ∀ t, t ≤ T →
      toConfig T (absRun t (startAbs M x T)) = run M t (toConfig T (startAbs M x T)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ n ih =>
      intro ht
      rw [absRun_succ]
      have ht' : n ≤ T := by omega
      have h0 : 0 < (absRun n (startAbs M x T)).wh := by
        have := absRun_wh_ge M T x n ht'
        omega
      have hhi : (absRun n (startAbs M x T)).wh < 2 * T := by
        have := absRun_wh_le M T x n
        omega
      rw [toConfig_absStep T (absRun n (startAbs M x T)) h0 hhi]
      rw [show run M (n + 1) (toConfig T (startAbs M x T))
            = stepCfg M (run M n (toConfig T (startAbs M x T))) from rfl]
      rw [ih ht']

/-! ### Padded-versus-blank tape equivalence -/

def TapeAgree (s t : Tape) : Prop :=
  s.cell = t.cell ∧
    (∀ i, s.left.getD i false = t.left.getD i false) ∧
    (∀ i, s.right.getD i false = t.right.getD i false)

theorem getD_tail (l : List Bool) (i : Nat) :
    l.tail.getD i false = l.getD (i + 1) false := by
  cases l with
  | nil => simp [List.tail]
  | cons a l => simp [List.tail, List.getD_cons_succ]

theorem headD_eq_getD (l : List Bool) : l.headD false = l.getD 0 false := by
  cases l <;> rfl

theorem TapeAgree.write (s t : Tape) (h : TapeAgree s t) (b : Bool) :
    TapeAgree (s.write b) (t.write b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Tape.write] using h.1
  · intro i; exact h.2.1 i
  · intro i; exact h.2.2 i

theorem TapeAgree.move (s t : Tape) (h : TapeAgree s t) (d : Dir) :
    TapeAgree (s.move d) (t.move d) := by
  cases d with
  | N => exact h
  | R =>
      simp only [Tape.move, Tape.moveR]
      refine ⟨?_, ?_, ?_⟩
      · show s.right.headD false = t.right.headD false
        rw [headD_eq_getD, headD_eq_getD]; exact h.2.2 0
      · intro i; cases i with
        | zero => show s.cell = t.cell; exact h.1
        | succ n => show s.left.getD n false = t.left.getD n false; exact h.2.1 n
      · intro i; rw [getD_tail, getD_tail]; exact h.2.2 (i + 1)
  | L =>
      simp only [Tape.move, Tape.moveL]
      refine ⟨?_, ?_, ?_⟩
      · show s.left.headD false = t.left.headD false
        rw [headD_eq_getD, headD_eq_getD]; exact h.2.1 0
      · intro i; rw [getD_tail, getD_tail]; exact h.2.1 (i + 1)
      · intro i; cases i with
        | zero => show s.cell = t.cell; exact h.1
        | succ n => show s.right.getD n false = t.right.getD n false; exact h.2.2 n

/-- Agreement of two configurations: same control, same input tapes, and work
tapes that differ only in blank padding. -/
def CfgAgree {M : Machine 1} (c₁ c₂ : Config 1 M) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputs = c₂.inputs ∧ TapeAgree c₁.work c₂.work

theorem stepCfg_cfgAgree {M : Machine 1} {c₁ c₂ : Config 1 M} (h : CfgAgree c₁ c₂) :
    CfgAgree (stepCfg M c₁) (stepCfg M c₂) := by
  obtain ⟨hs, hi, hw⟩ := h
  have hcell : c₁.work.cell = c₂.work.cell := hw.1
  have hread : (fun i => InTape.read (c₁.inputs i)) = (fun i => InTape.read (c₂.inputs i)) := by
    funext i; rw [hi]
  have hstep : M.step c₁.state (fun i => InTape.read (c₁.inputs i)) c₁.work.cell
      = M.step c₂.state (fun i => InTape.read (c₂.inputs i)) c₂.work.cell := by
    rw [hs, hread, hcell]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]; rw [hstep]
  · simp only [stepCfg]; rw [hstep]
    funext i; rw [hi]
  · simp only [stepCfg]; rw [hstep]
    exact TapeAgree.move (c₁.work.write _) (c₂.work.write _) (TapeAgree.write _ _ hw _) _

theorem padded_start_agree (M : Machine 1) (T : Nat) (x : BinStr) :
    CfgAgree (paddedStart M T x) (startCfg M (fun _ => x)) := by
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    simp only [paddedStart, startCfg, Tape.blank, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · intro i
    simp only [paddedStart, startCfg, Tape.blank, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem run_cfgAgree (M : Machine 1) (T : Nat) (x : BinStr) :
    ∀ t, CfgAgree (run M t (paddedStart M T x)) (run M t (startCfg M (fun _ => x))) := by
  intro t
  induction t with
  | zero => exact padded_start_agree M T x
  | succ n ih =>
      rw [run, run]
      exact stepCfg_cfgAgree ih

theorem run_padded_state_eq (M : Machine 1) (T : Nat) (x : BinStr) :
    (run M T (paddedStart M T x)).state = (run M T (startCfg M (fun _ => x))).state :=
  (run_cfgAgree M T x T).1

theorem tapeNetlist_eval_startCfg (M : Machine 1) (T n : Nat) (x : BinStr)
    (hn : n = x.length) :
    (tapeNetlist M T n).eval (bitOf x)
      = M.accept (run M T (startCfg M (fun _ => x))).state := by
  rw [tapeNetlist_eval M T n x hn]
  have h1 : (absRun T (startAbs M x T)).st = (run M T (paddedStart M T x)).state := by
    have h := congrArg (fun c : Config 1 M => c.state)
      (toConfig_absRun M T x T (Nat.le_refl T))
    rw [toConfig_startAbs] at h
    exact h
  rw [h1, run_padded_state_eq]



/-! ### Gate count -/

def layerWeight (M : Machine 1) (T n : Nat) : Nat :=
  sumNat ((stepVecExpr M T n).map Expr.weight)

theorem initGates_numGates (M : Machine 1) (T : Nat) :
    sumNat ((initGates M T).map Gate.numGates) = regCount M.Q T := by
  unfold initGates
  have h : ∀ l : List Nat,
      sumNat ((l.map (fun j => Gate.const (encAt T (startAbs M [] T) j))).map Gate.numGates)
        = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, Gate.numGates, sumNat]
        rw [ih]; simp only [List.length_cons]; omega
  simpa using h (List.range (regCount M.Q T))

theorem emitAll_numGates (es : List Expr) (env : List Nat) (k : Nat) :
    sumNat ((emitAll es env k).1.map Gate.numGates) = sumNat (es.map Expr.weight) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      dsimp only [emitAll]
      rw [List.map_append, sumNat_append]
      rw [Expr.emitEnv_numGates e env k]
      rw [ih (k + (Expr.emitEnv e env k).1.length)]
      simp [List.map_cons, sumNat]

theorem buildLayers_numGates (M : Machine 1) (T n : Nat) :
    ∀ (fuel k : Nat) (env : List Nat),
      sumNat ((buildLayers M T n fuel k env).1.map Gate.numGates)
        = fuel * layerWeight M T n := by
  intro fuel
  induction fuel with
  | zero => intro k env; simp [buildLayers, sumNat]
  | succ fuel ih =>
      intro k env
      dsimp only [buildLayers]
      rw [List.map_append, sumNat_append]
      rw [emitAll_numGates (stepVecExpr M T n) env k]
      rw [ih (k + (emitAll (stepVecExpr M T n) env k).1.length)
            (emitAll (stepVecExpr M T n) env k).2]
      unfold layerWeight
      rw [Nat.succ_mul, Nat.add_comm]

theorem buildAll_numGates (M : Machine 1) (T n : Nat) :
    sumNat ((buildAll M T n).1.map Gate.numGates) = T * layerWeight M T n := by
  unfold buildAll
  exact buildLayers_numGates M T n T (regCount M.Q T) (initOuts M T)

theorem acceptGates_numGates (M : Machine 1) (T n : Nat) :
    sumNat ((acceptGates M T n).map Gate.numGates) = (acceptExpr M T).weight := by
  unfold acceptGates
  exact Expr.emitEnv_numGates (acceptExpr M T) (buildAll M T n).2
    (regCount M.Q T + (buildAll M T n).1.length)

theorem tapeNetlist_numGates (M : Machine 1) (T n : Nat) :
    (tapeNetlist M T n).numGates
      = regCount M.Q T + T * layerWeight M T n + (acceptExpr M T).weight := by
  unfold tapeNetlist Netlist.numGates
  rw [show initGates M T ++ (buildAll M T n).1 ++ acceptGates M T n
        = initGates M T ++ ((buildAll M T n).1 ++ acceptGates M T n) from
      (List.append_assoc _ _ _)]
  rw [List.map_append, List.map_append, sumNat_append, sumNat_append]
  rw [initGates_numGates M T, buildAll_numGates M T n, acceptGates_numGates M T n]
  omega


theorem size_bound_helper (R T L A : Nat) :
    R + T * L + A ≤ 3 * ((R + T + A + 1) * (L + 1) * (T + 1)) := by
  have hTpos : 0 < T + 1 := by omega
  have hLpos : 0 < L + 1 := by omega
  have hSpos : 0 < R + T + A + 1 := by omega
  have hkpos : 0 < (L + 1) * (T + 1) := Nat.mul_pos hLpos hTpos
  have hR : R ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
    have h1 : R ≤ R + T + A + 1 := by omega
    have h2 : R + T + A + 1 ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
      have hbase : R + T + A + 1 ≤ (R + T + A + 1) * ((L + 1) * (T + 1)) :=
        Nat.le_mul_of_pos_right (R + T + A + 1) hkpos
      simpa [Nat.mul_assoc] using hbase
    exact Nat.le_trans h1 h2
  have hTL : T * L ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
    have h1 : T * L ≤ (T + 1) * (L + 1) := Nat.mul_le_mul (Nat.le_succ T) (Nat.le_succ L)
    have h2 : (T + 1) * (L + 1) ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
      have hbase : (L + 1) * (T + 1) ≤ (R + T + A + 1) * ((L + 1) * (T + 1)) :=
        Nat.le_mul_of_pos_left ((L + 1) * (T + 1)) hSpos
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hbase
    exact Nat.le_trans h1 h2
  have hA : A ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
    have h1 : A ≤ R + T + A + 1 := by omega
    have h2 : R + T + A + 1 ≤ (R + T + A + 1) * (L + 1) * (T + 1) := by
      have hbase : R + T + A + 1 ≤ (R + T + A + 1) * ((L + 1) * (T + 1)) :=
        Nat.le_mul_of_pos_right (R + T + A + 1) hkpos
      simpa [Nat.mul_assoc] using hbase
    exact Nat.le_trans h1 h2
  omega

/-- Explicit size bound: `numGates ≤ 3*(R+T+A+1)*(L+1)*(T+1)`, where
`R = regCount Q T = Q+5T+3`, `L` is the fixed per-layer gadget weight and `A`
the accept gadget's weight. -/
theorem tapeNetlist_numGates_le (M : Machine 1) (T n : Nat) :
    (tapeNetlist M T n).numGates
      ≤ 3 * ((regCount M.Q T + T + (acceptExpr M T).weight + 1)
              * (layerWeight M T n + 1) * (T + 1)) := by
  rw [tapeNetlist_numGates M T n]
  exact size_bound_helper (regCount M.Q T) T (layerWeight M T n) ((acceptExpr M T).weight)



/-! ### Input-boundedness -/

def HasInpLt (e : Expr) (b : Nat) : Prop := ∀ i, e.HasInp i → i < b

theorem muxE_hasInpLt {s t e : Expr} {b : Nat}
    (hs : HasInpLt s b) (ht : HasInpLt t b) (he : HasInpLt e b) :
    HasInpLt (muxE s t e) b := by
  intro i hi
  unfold muxE at hi
  simp only [Expr.HasInp] at hi
  rcases hi with (h1 | h2) | (h3 | h4)
  · exact hs i h1
  · exact ht i h2
  · exact hs i h3
  · exact he i h4

theorem selExpr_hasInpLt (n : Nat) (bits val : Nat → Expr) (b : Nat)
    (hb : ∀ i, i < n → HasInpLt (bits i) b)
    (hv : ∀ i, i < n → HasInpLt (val i) b) :
    HasInpLt (selExpr n bits val) b := by
  induction n with
  | zero => intro i hi; simp [selExpr, Expr.HasInp] at hi
  | succ m ih =>
      show HasInpLt (muxE (bits m) (val m) (selExpr m bits val)) b
      exact muxE_hasInpLt (hb m (by omega)) (hv m (by omega))
        (ih (fun i hi => hb i (by omega)) (fun i hi => hv i (by omega)))

theorem stateBit_hasInpLt (M : Machine 1) (T b q : Nat) : HasInpLt (stateBit M q) b := by
  intro i hi; simp [stateBit, Expr.HasInp] at hi
theorem inBit_hasInpLt (M : Machine 1) (T b p : Nat) : HasInpLt (inBit M T p) b := by
  intro i hi; simp [inBit, Expr.HasInp] at hi
theorem cellBit_hasInpLt (M : Machine 1) (T b p : Nat) : HasInpLt (cellBit M T p) b := by
  intro i hi; simp [cellBit, Expr.HasInp] at hi
theorem wheadBit_hasInpLt (M : Machine 1) (T b p : Nat) : HasInpLt (wheadBit M T p) b := by
  intro i hi; simp [wheadBit, Expr.HasInp] at hi

theorem readNone_hasInpLt (M : Machine 1) (T n b : Nat) : HasInpLt (readNoneExpr M T n) b := by
  unfold readNoneExpr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit_hasInpLt M T b i
  · intro i hi j hj; simp [Expr.HasInp] at hj

theorem readTrue_hasInpLt (M : Machine 1) (T n b : Nat) (hb : n ≤ b) :
    HasInpLt (readTrueExpr M T n) b := by
  unfold readTrueExpr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit_hasInpLt M T b i
  · intro i hi
    by_cases h : i < n
    · rw [if_pos h]; intro j hj; simp [Expr.HasInp] at hj; omega
    · rw [if_neg h]; intro j hj; simp [Expr.HasInp] at hj

theorem cellAtHead_hasInpLt (M : Machine 1) (T b : Nat) : HasInpLt (cellAtHeadExpr M T) b := by
  unfold cellAtHeadExpr
  apply selExpr_hasInpLt
  · intro i hi; exact wheadBit_hasInpLt M T b i
  · intro i hi; exact cellBit_hasInpLt M T b i

theorem readMux_hasInpLt (M : Machine 1) (T n b : Nat) (f : Option Bool → Expr)
    (hb : n ≤ b) (hf : ∀ x, HasInpLt (f x) b) : HasInpLt (readMux M T n f) b := by
  unfold readMux
  exact muxE_hasInpLt (readNone_hasInpLt M T n b) (hf none)
    (muxE_hasInpLt (readTrue_hasInpLt M T n b hb) (hf (some true)) (hf (some false)))

theorem cellMux_hasInpLt (M : Machine 1) (T b : Nat) (f : Bool → Expr)
    (hf : ∀ x, HasInpLt (f x) b) : HasInpLt (cellMux M T f) b := by
  unfold cellMux
  exact muxE_hasInpLt (cellAtHead_hasInpLt M T b) (hf true) (hf false)

theorem transMux_hasInpLt (M : Machine 1) (T n b : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Bool → Expr)
    (hb : n ≤ b) (hmk : ∀ q r w, HasInpLt (mk q r w) b) : HasInpLt (transMux M T n mk) b := by
  unfold transMux
  apply selExpr_hasInpLt
  · intro i hi; exact stateBit_hasInpLt M T b i
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]
      apply readMux_hasInpLt M T n b _ hb
      intro r; apply cellMux_hasInpLt M T b; intro w; exact hmk ⟨i, hq⟩ r w
    · rw [dif_neg hq]; intro j hj; simp [Expr.HasInp] at hj

theorem targetExpr_hasInpLt (de : Dir → Expr) (p' h b : Nat)
    (hde : ∀ d, HasInpLt (de d) b) : HasInpLt (targetExpr de p' h) b := by
  unfold targetExpr
  intro i hi
  simp only [Expr.HasInp, false_or] at hi
  rcases hi with hiN | hiR | hiL
  · exact hde Dir.N i hiN
  · exact hde Dir.R i hiR
  · exact hde Dir.L i hiL

theorem transMux_cf_hasInpLt (M : Machine 1) (T n b : Nat) (hb : n ≤ b)
    (mk : (q : Fin M.Q) → Option Bool → Bool → Expr)
    (hmk : ∀ q r w i, (mk q r w).HasInp i → False) : HasInpLt (transMux M T n mk) b := by
  apply transMux_hasInpLt M T n b mk hb
  intro q r w i hi; exact absurd hi (hmk q r w i)

theorem nextState_hasInpLt (M : Machine 1) (T n b : Nat) (q' : Fin M.Q) (hb : n ≤ b) :
    HasInpLt (nextStateExpr M T n q') b := by
  unfold nextStateExpr
  exact transMux_cf_hasInpLt M T n b hb _ (fun q r w i hi => by simp [Expr.HasInp] at hi)
theorem write_hasInpLt (M : Machine 1) (T n b : Nat) (hb : n ≤ b) : HasInpLt (writeExpr M T n) b := by
  unfold writeExpr
  exact transMux_cf_hasInpLt M T n b hb _ (fun q r w i hi => by simp [Expr.HasInp] at hi)
theorem workDir_hasInpLt (M : Machine 1) (T n b : Nat) (d : Dir) (hb : n ≤ b) : HasInpLt (workDirExpr M T n d) b := by
  unfold workDirExpr
  exact transMux_cf_hasInpLt M T n b hb _ (fun q r w i hi => by simp [Expr.HasInp] at hi)
theorem inputDir_hasInpLt (M : Machine 1) (T n b : Nat) (d : Dir) (hb : n ≤ b) : HasInpLt (inputDirExpr M T n d) b := by
  unfold inputDirExpr
  exact transMux_cf_hasInpLt M T n b hb _ (fun q r w i hi => by simp [Expr.HasInp] at hi)

theorem nextCell_hasInpLt (M : Machine 1) (T n b p : Nat) (hb : n ≤ b) :
    HasInpLt (nextCellExpr M T n p) b := by
  unfold nextCellExpr
  exact muxE_hasInpLt (wheadBit_hasInpLt M T b p) (write_hasInpLt M T n b hb) (cellBit_hasInpLt M T b p)

theorem nextWHead_hasInpLt (M : Machine 1) (T n b p' : Nat) (hb : n ≤ b) :
    HasInpLt (nextWHeadExpr M T n p') b := by
  unfold nextWHeadExpr
  apply selExpr_hasInpLt
  · intro i hi; exact wheadBit_hasInpLt M T b i
  · intro i hi; exact targetExpr_hasInpLt (workDirExpr M T n) p' i b (fun d => workDir_hasInpLt M T n b d hb)

theorem nextInHead_hasInpLt (M : Machine 1) (T n b p' : Nat) (hb : n ≤ b) :
    HasInpLt (nextInHeadExpr M T n p') b := by
  unfold nextInHeadExpr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit_hasInpLt M T b i
  · intro i hi; exact targetExpr_hasInpLt (inputDirExpr M T n) p' i b (fun d => inputDir_hasInpLt M T n b d hb)

theorem stepAt_hasInpLt (M : Machine 1) (T n b j : Nat) (hb : n ≤ b) :
    HasInpLt (stepAtExpr M T n j) b := by
  unfold stepAtExpr
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]; exact nextState_hasInpLt M T n b ⟨j, h1⟩ hb
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]; exact nextInHead_hasInpLt M T n b (j - M.Q) hb
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (2 * T + 1)
      · rw [if_pos h3]; exact nextCell_hasInpLt M T n b (j - (M.Q + (T + 1))) hb
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1)
        · rw [if_pos h4]; exact nextWHead_hasInpLt M T n b (j - (M.Q + (T + 1) + (2 * T + 1))) hb
        · rw [if_neg h4]; intro i hi; simp [Expr.HasInp] at hi

theorem stepVec_hasInpLt (M : Machine 1) (T n b : Nat) (hb : n ≤ b) :
    ∀ e ∈ stepVecExpr M T n, HasInpLt e b := by
  intro e he
  unfold stepVecExpr at he
  rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
  exact stepAt_hasInpLt M T n b j hb

theorem buildLayers_inputsBelow (M : Machine 1) (T n : Nat) :
    ∀ (fuel k : Nat) (env : List Nat) (b : Nat), n ≤ b →
      ∀ g ∈ (buildLayers M T n fuel k env).1, g.inputsBelow b := by
  intro fuel
  induction fuel with
  | zero => intro k env b hb g hg; simp [buildLayers] at hg
  | succ fuel ih =>
      intro k env b hb g hg
      dsimp only [buildLayers] at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact emitAll_inputsBelow (stepVecExpr M T n) env k b
          (fun e he i hi => stepVec_hasInpLt M T n b hb e he i hi) g hg
      · exact ih (k + (emitAll (stepVecExpr M T n) env k).1.length)
          (emitAll (stepVecExpr M T n) env k).2 b hb g hg

theorem initGates_inputsBelow (M : Machine 1) (T b : Nat) :
    ∀ g ∈ (initGates M T), g.inputsBelow b := by
  intro g hg
  unfold initGates at hg
  rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
  exact trivial

theorem acceptExpr_hasInpLt (M : Machine 1) (T b : Nat) : HasInpLt (acceptExpr M T) b := by
  unfold acceptExpr
  apply selExpr_hasInpLt
  · intro i hi; exact stateBit_hasInpLt M T b i
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]; intro j hj; simp [Expr.HasInp] at hj
    · rw [dif_neg hq]; intro j hj; simp [Expr.HasInp] at hj

theorem tapeNetlist_inputsBelow (M : Machine 1) (T n : Nat) :
    (tapeNetlist M T n).inputsBelow (n + 1) := by
  intro g hg
  unfold tapeNetlist at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact initGates_inputsBelow M T (n + 1) g hg
    · exact buildLayers_inputsBelow M T n T (regCount M.Q T) (initOuts M T) (n + 1) (by omega) g hg
  · unfold acceptGates at hg
    exact Expr.emitEnv_inputsBelow (acceptExpr M T) (buildAll M T n).2
      (regCount M.Q T + (buildAll M T n).1.length) (n + 1)
      (fun i hi => acceptExpr_hasInpLt M T (n + 1) i hi) g hg



/-! ### Machine to P/poly -/

/-- **`P ⊆ P/poly` in circuit form**, for a one-input-tape absorbing machine
with a polynomial step bound.  `hsize` is the explicit gate-count polynomial
supplied by `tapeNetlist_numGates_le` plus a polynomial bound on
`layerWeight`; everything else is assembled from the evaluation and
well-formedness theorems above. -/
theorem machineToPPoly (M : Machine 1) (habs : Absorbing M)
    (Tb : Nat → Nat) (f : BinStr → Bool)
    (hsize : ∃ a d : Nat, ∀ n : Nat, (tapeNetlist M (Tb n) n).numGates ≤ a * (n + 1) ^ d)
    (hf : ∀ x : BinStr,
      M.accept (run M (Tb x.length) (startCfg M (fun _ => x))).state = f x) :
    PPoly (fun x : BinStr => f x = true) := by
  obtain ⟨a, d, hb⟩ := hsize
  refine ⟨a, d, fun n => ?_⟩
  have hQ : 0 < M.Q := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  have hne : (tapeNetlist M (Tb n) n).gates ≠ [] := by
    unfold tapeNetlist
    apply List.ne_nil_of_length_pos
    rw [List.length_append, List.length_append, initGates_length]
    unfold regCount
    omega
  refine ⟨tapeNetlist M (Tb n) n, hne, hb n,
    tapeNetlist_wellFormed M (Tb n) n, tapeNetlist_inputsBelow M (Tb n) n, ?_⟩
  intro x hx
  show f x = true ↔ (tapeNetlist M (Tb n) n).eval (bitOf x) = true
  have hv := tapeNetlist_eval_startCfg M (Tb n) n x hx.symm
  have hfac := hf x
  rw [hx] at hfac
  rw [hv, hfac]



/-! ### Weight bounds for the gadget (polynomial size) -/

theorem weight_muxE (s t e : Expr) :
    (muxE s t e).weight = 2 * s.weight + t.weight + e.weight + 4 := by
  unfold muxE
  simp only [Expr.weight]
  omega

theorem selExpr_weight_le (n : Nat) (bits val : Nat → Expr) (Bb Bv : Nat)
    (hb : ∀ i, i < n → (bits i).weight ≤ Bb)
    (hv : ∀ i, i < n → (val i).weight ≤ Bv) :
    (selExpr n bits val).weight ≤ 1 + n * (2 * Bb + Bv + 4) := by
  induction n with
  | zero => simp [selExpr, Expr.weight]
  | succ m ih =>
      show (muxE (bits m) (val m) (selExpr m bits val)).weight ≤ 1 + (m + 1) * (2 * Bb + Bv + 4)
      rw [weight_muxE]
      have hbm := hb m (by omega)
      have hvm := hv m (by omega)
      have hih := ih (fun i hi => hb i (by omega)) (fun i hi => hv i (by omega))
      rw [show (m + 1) * (2 * Bb + Bv + 4) = m * (2 * Bb + Bv + 4) + (2 * Bb + Bv + 4) from
        Nat.succ_mul m _]
      have h1 : 2 * (bits m).weight ≤ 2 * Bb := Nat.mul_le_mul_left 2 hbm
      omega



/-! ### Stage A: leaf and read/cell weight bounds -/

theorem weight_reg (j : Nat) : (Expr.reg j).weight = 0 := rfl
theorem weight_inp (i : Nat) : (Expr.inp i).weight = 0 := rfl
theorem weight_cf (b : Bool) : (Expr.cf b).weight = 1 := rfl

theorem readNone_weight_le (M : Machine 1) (T n : Nat) :
    (readNoneExpr M T n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readNoneExpr
  have h := selExpr_weight_le (T + 1) (inBit M T) (fun p => Expr.cf (decide (n ≤ p))) 0 1
    (fun i hi => by unfold inBit; rw [weight_reg]; omega) (fun i hi => by rw [weight_cf]; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem readTrue_weight_le (M : Machine 1) (T n : Nat) :
    (readTrueExpr M T n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readTrueExpr
  have hv : ∀ i, i < T + 1 → (if i < n then Expr.inp i else Expr.cf false).weight ≤ 1 := by
    intro i hi
    by_cases h : i < n
    · rw [if_pos h, weight_inp]; omega
    · rw [if_neg h, weight_cf]; omega
  have h := selExpr_weight_le (T + 1) (inBit M T)
    (fun p => if p < n then Expr.inp p else Expr.cf false) 0 1
    (fun i hi => by unfold inBit; rw [weight_reg]; omega) hv
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem cellAtHead_weight_le (M : Machine 1) (T : Nat) :
    (cellAtHeadExpr M T).weight ≤ 9 * (M.Q + T + 2) := by
  unfold cellAtHeadExpr
  have h := selExpr_weight_le (2 * T + 1) (wheadBit M T) (cellBit M T) 0 0
    (fun i hi => by unfold wheadBit; rw [weight_reg]; omega)
    (fun i hi => by unfold cellBit; rw [weight_reg]; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega



theorem cellMux_cf_weight_le (M : Machine 1) (T : Nat) (g : Bool → Bool) :
    (cellMux M T (fun w => Expr.cf (g w))).weight ≤ 24 * (M.Q + T + 2) := by
  unfold cellMux
  rw [weight_muxE]
  have hc := cellAtHead_weight_le M T
  have hc' : 2 * (cellAtHeadExpr M T).weight ≤ 18 * (M.Q + T + 2) := by
    have := Nat.mul_le_mul_left 2 hc
    omega
  have h1 : (Expr.cf (g true)).weight ≤ 1 := by rw [weight_cf]; omega
  have h2 : (Expr.cf (g false)).weight ≤ 1 := by rw [weight_cf]; omega
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hsum : 2 * (cellAtHeadExpr M T).weight + (Expr.cf (g true)).weight
      + (Expr.cf (g false)).weight + 4
      ≤ 18 * (M.Q + T + 2) + 1 + 1 + 4 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc' h1) h2) (Nat.le_refl 4)
  have hval : 18 * (M.Q + T + 2) + 1 + 1 + 4 ≤ 24 * (M.Q + T + 2) := by omega
  exact Nat.le_trans hsum hval

theorem readMux_cf_weight_le (M : Machine 1) (T n : Nat) (g : Option Bool → Bool → Bool) :
    (readMux M T n (fun r => cellMux M T (fun w => Expr.cf (g r w)))).weight
      ≤ 104 * (M.Q + T + 2) := by
  unfold readMux
  rw [weight_muxE]
  rw [weight_muxE]
  dsimp only []
  have hn := readNone_weight_le M T n
  have ht := readTrue_weight_le M T n
  have h1 := cellMux_cf_weight_le M T (fun w => g none w)
  have h2 := cellMux_cf_weight_le M T (fun w => g (some true) w)
  have h3 := cellMux_cf_weight_le M T (fun w => g (some false) w)
  omega



theorem transMux_cf_weight_le (M : Machine 1) (T n : Nat)
    (h : (q : Fin M.Q) → Option Bool → Bool → Bool) :
    (transMux M T n (fun q r w => Expr.cf (h q r w))).weight
      ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold transMux
  have hb : ∀ i, i < M.Q → (stateBit M i).weight ≤ 0 := by
    intro i hi; unfold stateBit; rw [weight_reg]; omega
  have hv : ∀ i, i < M.Q →
      (if hi : i < M.Q then
        readMux M T n (fun r => cellMux M T (fun w => Expr.cf (h ⟨i, hi⟩ r w)))
       else Expr.cf false).weight ≤ 104 * (M.Q + T + 2) := by
    intro i hi
    rw [dif_pos hi]
    exact readMux_cf_weight_le M T n (fun r w => h ⟨i, hi⟩ r w)
  have hsel := selExpr_weight_le M.Q (stateBit M)
    (fun q => if hq : q < M.Q then
        readMux M T n (fun r => cellMux M T (fun w => Expr.cf (h ⟨q, hq⟩ r w)))
      else Expr.cf false) 0 (104 * (M.Q + T + 2)) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hQK : M.Q ≤ M.Q + T + 2 := by omega
  have hKK : M.Q + T + 2 ≤ (M.Q + T + 2) * (M.Q + T + 2) :=
    Nat.le_mul_of_pos_right (M.Q + T + 2) (by omega)
  have h1KK : 1 ≤ (M.Q + T + 2) * (M.Q + T + 2) := Nat.le_trans hK hKK
  have hQ : M.Q * (104 * (M.Q + T + 2) + 4)
      ≤ 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    have h1 : M.Q * (104 * (M.Q + T + 2) + 4)
        ≤ (M.Q + T + 2) * (104 * (M.Q + T + 2) + 4) := Nat.mul_le_mul hQK (Nat.le_refl _)
    have h2 : (M.Q + T + 2) * (104 * (M.Q + T + 2) + 4)
        ≤ 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
      have hdist : (M.Q + T + 2) * (104 * (M.Q + T + 2) + 4)
          = 104 * ((M.Q + T + 2) * (M.Q + T + 2)) + 4 * (M.Q + T + 2) := by
        rw [Nat.mul_add]
        rw [← Nat.mul_assoc]
        rw [Nat.mul_comm (M.Q + T + 2) 104]
        rw [Nat.mul_assoc]
        rw [Nat.mul_comm (M.Q + T + 2) 4]
      rw [hdist]
      have h4 : 4 * (M.Q + T + 2) ≤ 4 * ((M.Q + T + 2) * (M.Q + T + 2)) :=
        Nat.mul_le_mul_left 4 hKK
      have hsum : 104 * ((M.Q + T + 2) * (M.Q + T + 2)) + 4 * (M.Q + T + 2)
          ≤ 104 * ((M.Q + T + 2) * (M.Q + T + 2)) + 4 * ((M.Q + T + 2) * (M.Q + T + 2)) :=
        Nat.add_le_add_left h4 _
      have heq : 104 * ((M.Q + T + 2) * (M.Q + T + 2)) + 4 * ((M.Q + T + 2) * (M.Q + T + 2))
          = 108 * ((M.Q + T + 2) * (M.Q + T + 2)) := by rw [← Nat.add_mul]
      have hle : 108 * ((M.Q + T + 2) * (M.Q + T + 2))
          ≤ 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      calc 104 * ((M.Q + T + 2) * (M.Q + T + 2)) + 4 * (M.Q + T + 2)
          ≤ 108 * ((M.Q + T + 2) * (M.Q + T + 2)) := by omega
        _ ≤ 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) := hle
    exact Nat.le_trans h1 h2
  have hfin : 1 + M.Q * (104 * (M.Q + T + 2) + 4)
      ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    have hstep1 : 1 + M.Q * (104 * (M.Q + T + 2) + 4)
        ≤ 1 + 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) := Nat.add_le_add_left hQ 1
    have hstep2 : 1 + 1100 * ((M.Q + T + 2) * (M.Q + T + 2))
        ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
      have heq : 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) + ((M.Q + T + 2) * (M.Q + T + 2))
          = 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
        have h := Nat.add_mul 1100 1 ((M.Q + T + 2) * (M.Q + T + 2))
        rw [Nat.one_mul] at h
        rw [← h]
      calc 1 + 1100 * ((M.Q + T + 2) * (M.Q + T + 2))
          = 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) + 1 := by omega
        _ ≤ 1100 * ((M.Q + T + 2) * (M.Q + T + 2)) + ((M.Q + T + 2) * (M.Q + T + 2)) :=
            Nat.add_le_add_left h1KK _
        _ = 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := heq
    exact Nat.le_trans hstep1 hstep2
  exact Nat.le_trans hsel hfin


theorem targetExpr_weight_le (de : Dir → Expr) (p' h B : Nat)
    (hde : ∀ d, (de d).weight ≤ B) :
    (targetExpr de p' h).weight ≤ 3 * B + 8 := by
  unfold targetExpr
  dsimp only [Expr.weight]
  have hN := hde Dir.N; have hR := hde Dir.R; have hL := hde Dir.L
  omega



theorem nextState_weight_le (M : Machine 1) (T n : Nat) (q' : Fin M.Q) :
    (nextStateExpr M T n q').weight ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold nextStateExpr
  exact transMux_cf_weight_le M T n (fun q r w => decide ((M.step q (fun _ => r) w).1 = q'))

theorem write_weight_le (M : Machine 1) (T n : Nat) :
    (writeExpr M T n).weight ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold writeExpr
  exact transMux_cf_weight_le M T n (fun q r w => (M.step q (fun _ => r) w).2.1)

theorem workDir_weight_le (M : Machine 1) (T n : Nat) (d : Dir) :
    (workDirExpr M T n d).weight ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold workDirExpr
  exact transMux_cf_weight_le M T n (fun q r w => decide ((M.step q (fun _ => r) w).2.2.1 = d))

theorem inputDir_weight_le (M : Machine 1) (T n : Nat) (d : Dir) :
    (inputDirExpr M T n d).weight ≤ 1101 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold inputDirExpr
  exact transMux_cf_weight_le M T n (fun q r w => decide ((M.step q (fun _ => r) w).2.2.2 0 = d))

theorem nextCell_weight_le (M : Machine 1) (T n : Nat) (p : Nat) :
    (nextCellExpr M T n p).weight ≤ 1200 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold nextCellExpr
  rw [weight_muxE]
  have hw := write_weight_le M T n
  have hb : (wheadBit M T p).weight ≤ 0 := by unfold wheadBit; rw [weight_reg]; omega
  have hc : (cellBit M T p).weight ≤ 0 := by unfold cellBit; rw [weight_reg]; omega
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have hXpos : 1 ≤ X := by
    rw [← hX]; have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1; simpa using this
  have hwX : (writeExpr M T n).weight ≤ 1101 * X := by rw [← hX]; exact hw
  omega

theorem workDir_target_weight_le (M : Machine 1) (T n : Nat) (p' h : Nat) :
    (targetExpr (workDirExpr M T n) p' h).weight ≤ 3400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  have ht := targetExpr_weight_le (workDirExpr M T n) p' h
    (1101 * ((M.Q + T + 2) * (M.Q + T + 2))) (fun d => workDir_weight_le M T n d)
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have htX : (targetExpr (workDirExpr M T n) p' h).weight ≤ 3 * (1101 * X) + 8 := by
    rw [← hX]; exact ht
  have hXpos : 1 ≤ X := by
    rw [← hX]; have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1; simpa using this
  omega



theorem nextWHead_weight_le (M : Machine 1) (T n : Nat) (p' : Nat) :
    (nextWHeadExpr M T n p').weight
      ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold nextWHeadExpr
  have hb : ∀ i, i < 2 * T + 1 → (wheadBit M T i).weight ≤ 0 := by
    intro i hi; unfold wheadBit; rw [weight_reg]; omega
  have hv : ∀ i, i < 2 * T + 1 →
      (targetExpr (workDirExpr M T n) p' i).weight ≤ 3400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    intro i hi; exact workDir_target_weight_le M T n p' i
  have hsel := selExpr_weight_le (2 * T + 1) (wheadBit M T)
    (fun i => targetExpr (workDirExpr M T n) p' i) 0
    (3400 * ((M.Q + T + 2) * (M.Q + T + 2))) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have hKpos : 1 ≤ M.Q + T + 2 := by omega
  have hXpos : 1 ≤ X := by
    rw [← hX]; have := Nat.mul_le_mul hKpos hKpos; simpa using this
  have hselX : (nextWHeadExpr M T n p').weight ≤ 1 + (2 * T + 1) * (3400 * X + 4) := by
    rw [← hX]; exact hsel
  have h2T : 2 * T + 1 ≤ 3 * (M.Q + T + 2) := by omega
  have hle : 3400 * X + 4 ≤ 3404 * X := by
    have h4 : 4 ≤ 4 * X := Nat.mul_le_mul_left 4 hXpos
    omega
  have hmul : (2 * T + 1) * (3400 * X + 4) ≤ (3 * (M.Q + T + 2)) * (3404 * X) :=
    Nat.mul_le_mul h2T hle
  have heq : (3 * (M.Q + T + 2)) * (3404 * X) = 10212 * ((M.Q + T + 2) * X) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hN : (2 * T + 1) * (3400 * X + 4) ≤ 10212 * ((M.Q + T + 2) * X) := heq ▸ hmul
  have hKXpos : 1 ≤ (M.Q + T + 2) * X := by
    exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  calc (nextWHeadExpr M T n p').weight
      ≤ 1 + (2 * T + 1) * (3400 * X + 4) := hselX
    _ ≤ 1 + 10212 * ((M.Q + T + 2) * X) := Nat.add_le_add_left hN 1
    _ ≤ 11000 * ((M.Q + T + 2) * X) := by omega

theorem nextInHead_weight_le (M : Machine 1) (T n : Nat) (p' : Nat) :
    (nextInHeadExpr M T n p').weight
      ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold nextInHeadExpr
  have hb : ∀ i, i < T + 1 → (inBit M T i).weight ≤ 0 := by
    intro i hi; unfold inBit; rw [weight_reg]; omega
  have hv : ∀ i, i < T + 1 →
      (targetExpr (inputDirExpr M T n) p' i).weight ≤ 3400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    intro i hi
    have ht := targetExpr_weight_le (inputDirExpr M T n) p' i
      (1101 * ((M.Q + T + 2) * (M.Q + T + 2))) (fun d => inputDir_weight_le M T n d)
    generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
    have htX : (targetExpr (inputDirExpr M T n) p' i).weight ≤ 3 * (1101 * X) + 8 := by
      rw [← hX]; exact ht
    have hXpos : 1 ≤ X := by
      rw [← hX]; have h1 : 1 ≤ M.Q + T + 2 := by omega
      have := Nat.mul_le_mul h1 h1; simpa using this
    omega
  have hsel := selExpr_weight_le (T + 1) (inBit M T)
    (fun i => targetExpr (inputDirExpr M T n) p' i) 0
    (3400 * ((M.Q + T + 2) * (M.Q + T + 2))) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have hKpos : 1 ≤ M.Q + T + 2 := by omega
  have hXpos : 1 ≤ X := by
    rw [← hX]; have := Nat.mul_le_mul hKpos hKpos; simpa using this
  have hselX : (nextInHeadExpr M T n p').weight ≤ 1 + (T + 1) * (3400 * X + 4) := by
    rw [← hX]; exact hsel
  have hT1 : T + 1 ≤ 3 * (M.Q + T + 2) := by omega
  have hle : 3400 * X + 4 ≤ 3404 * X := by
    have h4 : 4 ≤ 4 * X := Nat.mul_le_mul_left 4 hXpos
    omega
  have hmul : (T + 1) * (3400 * X + 4) ≤ (3 * (M.Q + T + 2)) * (3404 * X) :=
    Nat.mul_le_mul hT1 hle
  have heq : (3 * (M.Q + T + 2)) * (3404 * X) = 10212 * ((M.Q + T + 2) * X) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hN : (T + 1) * (3400 * X + 4) ≤ 10212 * ((M.Q + T + 2) * X) := heq ▸ hmul
  have hKXpos : 1 ≤ (M.Q + T + 2) * X := by
    exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  calc (nextInHeadExpr M T n p').weight
      ≤ 1 + (T + 1) * (3400 * X + 4) := hselX
    _ ≤ 1 + 10212 * ((M.Q + T + 2) * X) := Nat.add_le_add_left hN 1
    _ ≤ 11000 * ((M.Q + T + 2) * X) := by omega



theorem kk_le_k3 (K : Nat) (hK : 1 ≤ K) : K * K ≤ K * (K * K) :=
  Nat.mul_le_mul_left K (Nat.le_mul_of_pos_right K (by omega))

theorem c_kk_le (c K : Nat) (hc : c ≤ 11000) (hK : 1 ≤ K) :
    c * (K * K) ≤ 11000 * (K * (K * K)) :=
  Nat.le_trans (Nat.mul_le_mul_right (K * K) hc)
    (Nat.mul_le_mul_left 11000 (kk_le_k3 K hK))

theorem one_le_k3 (K : Nat) (hK : 1 ≤ K) : 1 ≤ K * (K * K) := by
  have h2 : 1 ≤ K * K := by have := Nat.mul_le_mul hK hK; simpa using this
  have h3 : 1 ≤ K * (K * K) := by have := Nat.mul_le_mul hK h2; simpa using this
  exact h3

theorem stepAt_weight_le (M : Machine 1) (T n j : Nat) :
    (stepAtExpr M T n j).weight
      ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold stepAtExpr
  have hK : 1 ≤ M.Q + T + 2 := by omega
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]
    exact Nat.le_trans (nextState_weight_le M T n ⟨j, h1⟩) (c_kk_le 1101 _ (by omega) hK)
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]
      exact nextInHead_weight_le M T n (j - M.Q)
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (2 * T + 1)
      · rw [if_pos h3]
        exact Nat.le_trans (nextCell_weight_le M T n _) (c_kk_le 1200 _ (by omega) hK)
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (2 * T + 1) + (2 * T + 1)
        · rw [if_pos h4]
          exact nextWHead_weight_le M T n _
        · rw [if_neg h4]
          show (Expr.cf false).weight ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))
          rw [weight_cf]
          have h3pos := one_le_k3 (M.Q + T + 2) hK
          have hbig : 1 ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) :=
            Nat.le_trans h3pos (Nat.le_mul_of_pos_left _ (by omega : 0 < 11000))
          omega

theorem sumNat_map_le {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : sumNat (l.map f) ≤ l.length * B := by
  induction l with
  | nil => simp [sumNat]
  | cons a l ih =>
      simp only [List.map_cons, sumNat, List.length_cons]
      have ha := h a (by simp)
      have hil := ih (fun x hx => h x (by simp [hx]))
      calc f a + sumNat (List.map f l) ≤ B + l.length * B := Nat.add_le_add ha hil
        _ = (l.length + 1) * B := by rw [Nat.succ_mul]; omega

theorem stepVec_weight_le (M : Machine 1) (T n : Nat) (j : Nat)
    (hj : j < regCount M.Q T) :
    (stepAtExpr M T n j).weight
      ≤ 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) :=
  stepAt_weight_le M T n j

theorem layerWeight_le (M : Machine 1) (T n : Nat) :
    layerWeight M T n
      ≤ 99000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
  unfold layerWeight stepVecExpr
  rw [List.map_map]
  have h := sumNat_map_le (List.range (regCount M.Q T))
    (fun j => (stepAtExpr M T n j).weight) (11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))
    (fun j hj => stepAt_weight_le M T n j)
  have hlen : (List.range (regCount M.Q T)).length = regCount M.Q T := by simp
  rw [hlen] at h
  have hR : regCount M.Q T ≤ 9 * (M.Q + T + 2) := by unfold regCount; omega
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hpos : 0 < 11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) :=
    Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (by omega : 0 < 1) (one_le_k3 (M.Q + T + 2) hK))
  have hmul : regCount M.Q T * (11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))
      ≤ (9 * (M.Q + T + 2)) * (11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) :=
    Nat.mul_le_mul_right _ hR
  have heq : (9 * (M.Q + T + 2)) * (11000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))
      = 99000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact heq ▸ (Nat.le_trans h hmul)



theorem acceptExpr_weight_le (M : Machine 1) (T : Nat) :
    (acceptExpr M T).weight ≤ 6 * (M.Q + T + 2) := by
  unfold acceptExpr
  have hb : ∀ i, i < M.Q → (stateBit M i).weight ≤ 0 := by
    intro i hi; unfold stateBit; rw [weight_reg]; omega
  have hv : ∀ i, i < M.Q →
      (if hq : i < M.Q then Expr.cf (M.accept ⟨i, hq⟩) else Expr.cf false).weight ≤ 1 := by
    intro i hi; rw [dif_pos hi, weight_cf]; omega
  have h := selExpr_weight_le M.Q (stateBit M)
    (fun q => if hq : q < M.Q then Expr.cf (M.accept ⟨q, hq⟩) else Expr.cf false) 0 1 hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem tapeNetlist_numGates_k6 (M : Machine 1) (T n : Nat) :
    (tapeNetlist M T n).numGates
      ≤ 11000000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
  have hb := tapeNetlist_numGates_le M T n
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hR : regCount M.Q T ≤ 9 * (M.Q + T + 2) := by unfold regCount; omega
  have hT : T ≤ M.Q + T + 2 := by omega
  have hA := acceptExpr_weight_le M T
  have hS : regCount M.Q T + T + (acceptExpr M T).weight + 1 ≤ 17 * (M.Q + T + 2) := by omega
  have hL := layerWeight_le M T n
  have hK4 : 1 ≤ ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
    have h2 : 0 < M.Q + T + 2 := by omega
    exact Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h2))
  have hL1 : layerWeight M T n + 1 ≤ 99001 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by omega
  have hT1 : T + 1 ≤ 2 * (M.Q + T + 2) := by omega
  have hprod : (regCount M.Q T + T + (acceptExpr M T).weight + 1)
        * (layerWeight M T n + 1) * (T + 1)
      ≤ (17 * (M.Q + T + 2)) * (99001 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))) * (2 * (M.Q + T + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hS hL1) hT1
  have hmono : (17 * (M.Q + T + 2)) * (99001 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))) * (2 * (M.Q + T + 2))
      = (17 * 99001 * 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hfin : 3 * ((regCount M.Q T + T + (acceptExpr M T).weight + 1)
        * (layerWeight M T n + 1) * (T + 1)) ≤ 11000000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
    have hm := Nat.mul_le_mul_left 3 hprod
    rw [hmono] at hm
    have heq : 3 * (3366034 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))))) = 10098102 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [heq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans hb hfin


theorem tapeNetlist_numGates_poly (M : Machine 1) (c deg : Nat) :
    ∃ a d : Nat, ∀ n : Nat,
      (tapeNetlist M (c * (n + 1) ^ deg) n).numGates ≤ a * (n + 1) ^ d := by
  refine ⟨11000000 * (27 * (M.Q + c + 2)) ^ 6, 6 * Nat.max deg 1, fun n => ?_⟩
  have hb := tapeNetlist_numGates_k6 M (c * (n + 1) ^ deg) n
  have hK6eq : ((M.Q + c * (n + 1) ^ deg + 2) * ((M.Q + c * (n + 1) ^ deg + 2) * ((M.Q + c * (n + 1) ^ deg + 2) * ((M.Q + c * (n + 1) ^ deg + 2) * ((M.Q + c * (n + 1) ^ deg + 2) * (M.Q + c * (n + 1) ^ deg + 2)))))) = (M.Q + c * (n + 1) ^ deg + 2) ^ 6 := by
    rw [show (M.Q + c * (n + 1) ^ deg + 2) ^ 6
          = (((((M.Q + c * (n + 1) ^ deg + 2) * (M.Q + c * (n + 1) ^ deg + 2)) * (M.Q + c * (n + 1) ^ deg + 2)) * (M.Q + c * (n + 1) ^ deg + 2)) * (M.Q + c * (n + 1) ^ deg + 2)) * (M.Q + c * (n + 1) ^ deg + 2) from by
      simp [Nat.pow_succ]]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hK6eq] at hb
  have hdeg : deg ≤ Nat.max deg 1 := Nat.le_max_left _ _
  have hNpos : 0 < n + 1 := by omega
  have hN1 : 1 ≤ (n + 1) ^ Nat.max deg 1 := Nat.one_le_pow _ _ hNpos
  have hE : 1 ≤ 9 * (M.Q + c + 2) := by omega
  have h1 : M.Q ≤ 9 * (M.Q + c + 2) * (n + 1) ^ Nat.max deg 1 := by
    have : M.Q ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : c * (n + 1) ^ deg ≤ 9 * (M.Q + c + 2) * (n + 1) ^ Nat.max deg 1 := by
    have hp : (n + 1) ^ deg ≤ (n + 1) ^ Nat.max deg 1 := Nat.pow_le_pow_right hNpos hdeg
    have hc : c ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.mul_le_mul hc hp
  have h3 : 2 ≤ 9 * (M.Q + c + 2) * (n + 1) ^ Nat.max deg 1 := by
    have : 2 ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hKle : M.Q + c * (n + 1) ^ deg + 2 ≤ ((27 * (M.Q + c + 2)) * (n + 1) ^ Nat.max deg 1) := by
    have : M.Q + c * (n + 1) ^ deg + 2 ≤ 3 * (9 * (M.Q + c + 2) * (n + 1) ^ Nat.max deg 1) := by omega
    rw [show 3 * (9 * (M.Q + c + 2) * (n + 1) ^ Nat.max deg 1)
          = (27 * (M.Q + c + 2)) * (n + 1) ^ Nat.max deg 1 from by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]] at this
    exact this
  have hpow : (M.Q + c * (n + 1) ^ deg + 2) ^ 6
      ≤ ((27 * (M.Q + c + 2)) * (n + 1) ^ Nat.max deg 1) ^ 6 :=
    Nat.pow_le_pow_left hKle 6
  have hsplit : ((27 * (M.Q + c + 2)) * (n + 1) ^ Nat.max deg 1) ^ 6
      = (27 * (M.Q + c + 2)) ^ 6 * ((n + 1) ^ Nat.max deg 1) ^ 6 := Nat.mul_pow _ _ 6
  have hnn : ((n + 1) ^ Nat.max deg 1) ^ 6 = (n + 1) ^ (6 * Nat.max deg 1) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [hsplit, hnn] at hpow
  calc (tapeNetlist M (c * (n + 1) ^ deg) n).numGates
      ≤ 11000000 * (M.Q + c * (n + 1) ^ deg + 2) ^ 6 := hb
    _ ≤ 11000000 * ((27 * (M.Q + c + 2)) ^ 6 * (n + 1) ^ (6 * Nat.max deg 1)) :=
        Nat.mul_le_mul_left _ hpow
    _ = (11000000 * (27 * (M.Q + c + 2)) ^ 6) * (n + 1) ^ (6 * Nat.max deg 1) :=
        (Nat.mul_assoc _ _ _).symm

theorem machineToPPoly_poly (M : Machine 1) (habs : Absorbing M) (c deg : Nat)
    (f : BinStr → Bool)
    (hf : ∀ x : BinStr,
      M.accept (run M (c * (x.length + 1) ^ deg) (startCfg M (fun _ => x))).state = f x) :
    PPoly (fun x : BinStr => f x = true) := by
  obtain ⟨a, d, hsize⟩ := tapeNetlist_numGates_poly M c deg
  exact machineToPPoly M habs (fun n => c * (n + 1) ^ deg) f ⟨a, d, hsize⟩ hf



/-! ### Capstone: `PolyTime → PPoly` and `InP ⊆ P/poly` -/

theorem polyTime_to_PPoly (f : BinStr → Bool) (h : PolyTime f) :
    PPoly (fun x => f x = true) := by
  obtain ⟨M, deg, c, hAbs, hbound⟩ := h
  refine machineToPPoly_poly M hAbs c deg f ?_
  intro x
  obtain ⟨t, htle, hhalt, hacc⟩ := hbound (fun _ => x)
  have hT : c * (x.length + 1) ^ deg = t + (c * (x.length + 1) ^ deg - t) :=
    (Nat.add_sub_of_le htle).symm
  rw [hT]
  rw [Absorbing.accept_stable hAbs (startCfg M (fun _ => x)) t hhalt
        (c * (x.length + 1) ^ deg - t)]
  exact hacc

theorem inP_subset_PPoly (L : Language) (h : InP L) : PPoly L := by
  obtain ⟨f, hpoly, hiff⟩ := h
  exact PPoly_congr (fun x => (hiff x).symm) (polyTime_to_PPoly f hpoly)


end Expr

end PPTapeCircuit
end PVNP

#print axioms PVNP.PPTapeCircuit.Expr.polyTime_to_PPoly
#print axioms PVNP.PPTapeCircuit.Expr.inP_subset_PPoly
