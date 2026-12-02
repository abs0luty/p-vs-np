/-
Two-input-tape semantic core for `Machine 2`.

The circuit construction in `PVNP.PPTapeCircuit` is specialised to `Machine 1`.
This module starts the `Machine 2` analogue: the absolute configuration carries
two input heads `ipos1, ipos2` and two input words `x1, x2`, while the work tape
(one tape, cell array + head) is unchanged and reuses the generic `seg`,
`leftOf`, `rightOf` machinery.

Proved here:
  * `absInputRead_eq_read`
  * `toConfig2_absStep`  (one abstract step commutes with `stepCfg`)
  * `toConfig2_startAbs`, `toConfig2_absRun`  (multi-step decode)

Still to do for the full two-tape compute circuit: the `enc2` register block
(two extra `T+1`-bit head blocks), the step gadget expressions, `buildAll2`,
`tapeNetlist_eval_startCfg` for `Machine 2`, and the size bound.
-/
import PVNP.PPTapeCircuit

namespace PVNP
namespace PPTwoTape

open PPTapeCircuit.Expr

/-! ## Input reads -/

def absInputRead (x : BinStr) (pos : Nat) : Option Bool :=
  if pos < x.length then some (x.getD pos false) else none

theorem absInputRead_eq_read (x : BinStr) (pos : Nat) :
    InTape.read ⟨x, pos⟩ = absInputRead x pos := by
  simp only [InTape.read, absInputRead]
  by_cases h : pos < x.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have hle : x.length ≤ pos := by omega
    simp [h, List.getElem?_eq_none hle]

/-! ## Absolute configuration and step -/

structure AbsCfg2 (M : Machine 2) where
  st : Fin M.Q
  ipos1 : Nat
  ipos2 : Nat
  x1 : BinStr
  x2 : BinStr
  cells : Nat → Bool
  wh : Nat

def absCell2 {M : Machine 2} (A : AbsCfg2 M) : Bool := A.cells A.wh

def absStep2 {M : Machine 2} (A : AbsCfg2 M) : AbsCfg2 M :=
  let s := M.step A.st
    (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
    (absCell2 A)
  { st := s.1
    ipos1 := shiftHead A.ipos1 (s.2.2.2 0)
    ipos2 := shiftHead A.ipos2 (s.2.2.2 1)
    x1 := A.x1
    x2 := A.x2
    cells := fun p => if p = A.wh then s.2.1 else A.cells p
    wh := shiftHead A.wh s.2.2.1 }

def absRun2 {M : Machine 2} : Nat → AbsCfg2 M → AbsCfg2 M
  | 0, A => A
  | n + 1, A => absRun2 n (absStep2 A)

theorem absRun2_succ {M : Machine 2} : ∀ (n : Nat) (A : AbsCfg2 M),
    absRun2 (n + 1) A = absStep2 (absRun2 n A) := by
  intro n
  induction n with
  | zero => intro A; rfl
  | succ n ih =>
      intro A
      show absRun2 (n + 1) (absStep2 A) = absStep2 (absRun2 (n + 1) A)
      rw [ih (absStep2 A)]
      rfl

def startAbs2 (M : Machine 2) (x w : BinStr) (T : Nat) : AbsCfg2 M :=
  { st := M.start, ipos1 := 0, ipos2 := 0, x1 := x, x2 := w,
    cells := fun _ => false, wh := T }

def paddedStart2 (M : Machine 2) (T : Nat) (x w : BinStr) : Config 2 M :=
  { state := M.start
    inputs := fun i => if i = 0 then ⟨x, 0⟩ else ⟨w, 0⟩
    work := { left := List.replicate T false, cell := false,
              right := List.replicate T false } }

def workOf2 {M : Machine 2} (T : Nat) (A : AbsCfg2 M) : Tape :=
  { left := leftOf A.cells A.wh
    cell := A.cells A.wh
    right := rightOf A.cells A.wh (2 * T + 1) }

def toConfig2 {M : Machine 2} (T : Nat) (A : AbsCfg2 M) : Config 2 M where
  state := A.st
  inputs := fun i => if i = 0 then ⟨A.x1, A.ipos1⟩ else ⟨A.x2, A.ipos2⟩
  work := workOf2 T A

theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

theorem InTape_move_eq_shiftHead (t : InTape) (d : Dir) :
    t.move d = { t with pos := shiftHead t.pos d } := by
  cases d <;> rfl

theorem toConfig2_input_read (T : Nat) (A : AbsCfg2 M) (i : Fin 2) :
    InTape.read ((toConfig2 T A).inputs i)
      = (if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2) := by
  by_cases h : i = 0
  · simp [toConfig2, h, absInputRead_eq_read]
  · simp [toConfig2, h, absInputRead_eq_read]

/-! ## Work-tape step lemmas (identical to the one-tape case) -/

theorem workOf2_N {M : Machine 2} (T : Nat) (st : Fin M.Q) (ip1 ip2 : Nat)
    (xx1 xx2 : BinStr) (A : AbsCfg2 M) (wr : Bool) :
    workOf2 T { st := st, ipos1 := ip1, ipos2 := ip2, x1 := xx1, x2 := xx2,
                cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh }
      = { left := (workOf2 T A).left, cell := wr, right := (workOf2 T A).right } := by
  unfold workOf2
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

theorem workOf2_R {M : Machine 2} (T : Nat) (st : Fin M.Q) (ip1 ip2 : Nat)
    (xx1 xx2 : BinStr) (A : AbsCfg2 M) (wr : Bool) (h : A.wh < 2 * T) :
    workOf2 T { st := st, ipos1 := ip1, ipos2 := ip2, x1 := xx1, x2 := xx2,
                cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh + 1 }
      = { left := wr :: (workOf2 T A).left,
          cell := (workOf2 T A).right.headD false,
          right := (workOf2 T A).right.tail } := by
  unfold workOf2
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

theorem workOf2_L {M : Machine 2} (T : Nat) (st : Fin M.Q) (ip1 ip2 : Nat)
    (xx1 xx2 : BinStr) (A : AbsCfg2 M) (wr : Bool) (h0 : 0 < A.wh)
    (hhi : A.wh < 2 * T + 1) :
    workOf2 T { st := st, ipos1 := ip1, ipos2 := ip2, x1 := xx1, x2 := xx2,
                cells := fun p => if p = A.wh then wr else A.cells p, wh := A.wh - 1 }
      = { left := (workOf2 T A).left.tail,
          cell := (workOf2 T A).left.headD false,
          right := wr :: (workOf2 T A).right } := by
  unfold workOf2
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

theorem toConfig2_absStep {M : Machine 2} (T : Nat) (A : AbsCfg2 M)
    (h0 : 0 < A.wh) (hhi : A.wh < 2 * T) :
    toConfig2 T (absStep2 A) = stepCfg M (toConfig2 T A) := by
  have hread : (fun i : Fin 2 => InTape.read ((toConfig2 T A).inputs i))
      = (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2) :=
    funext (fun i => toConfig2_input_read T A i)
  have hstep : M.step (toConfig2 T A).state
        (fun i => InTape.read ((toConfig2 T A).inputs i)) (toConfig2 T A).work.cell
      = M.step A.st
          (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
          (absCell2 A) := by
    rw [hread]; rfl
  simp only [stepCfg, absStep2]
  rw [hstep]
  generalize hs : M.step A.st
    (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
    (absCell2 A) = s
  obtain ⟨qt, wr, wd, idir⟩ := s
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    rcases fin2_eq_zero_or_one i with h | h <;> subst h <;>
      simp [toConfig2, InTape_move_eq_shiftHead]
  · cases wd with
    | N =>
        simp only [toConfig2, shiftHead]
        rw [workOf2_N]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]
    | R =>
        simp only [toConfig2, shiftHead]
        rw [workOf2_R _ _ _ _ _ _ A wr hhi]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]
    | L =>
        simp only [toConfig2, shiftHead]
        rw [workOf2_L _ _ _ _ _ _ A wr h0 (by omega)]
        simp [Tape.move, Tape.write, Tape.moveR, Tape.moveL, List.headD]

theorem toConfig2_startAbs (M : Machine 2) (T : Nat) (x w : BinStr) :
    toConfig2 T (startAbs2 M x w T) = paddedStart2 M T x w := by
  unfold toConfig2 paddedStart2 startAbs2 workOf2 leftOf rightOf
  rw [show (seg (fun _ => false) 0 T).reverse = List.replicate T false from by
        rw [seg_const]; simp [List.reverse_replicate]]
  rw [show seg (fun _ => false) (T + 1) (2 * T + 1) = List.replicate T false from by
        rw [seg_const]; congr 1; omega]

/-! ## Step projections -/

theorem absStep2_ipos1 {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).ipos1 =
      shiftHead A.ipos1
        ((M.step A.st
          (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
          (absCell2 A)).2.2.2 0) := rfl

theorem absStep2_ipos2 {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).ipos2 =
      shiftHead A.ipos2
        ((M.step A.st
          (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
          (absCell2 A)).2.2.2 1) := rfl

theorem absStep2_wh {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).wh =
      shiftHead A.wh
        ((M.step A.st
          (fun i => if i = 0 then absInputRead A.x1 A.ipos1 else absInputRead A.x2 A.ipos2)
          (absCell2 A)).2.2.1) := rfl

/-! ## Trajectory bounds

Same induction as the one-tape case: each head moves by at most one per step,
and the work head starts at `T`. -/

theorem absRun2_ipos1_le (M : Machine 2) (T : Nat) (x w : BinStr) :
    ∀ s, (absRun2 s (startAbs2 M x w T)).ipos1 ≤ s := by
  intro s
  induction s with
  | zero => simp [absRun2, startAbs2]
  | succ n ih =>
      rw [absRun2_succ, absStep2_ipos1]
      exact Nat.le_trans (shiftHead_le _ _) (by omega)

theorem absRun2_ipos2_le (M : Machine 2) (T : Nat) (x w : BinStr) :
    ∀ s, (absRun2 s (startAbs2 M x w T)).ipos2 ≤ s := by
  intro s
  induction s with
  | zero => simp [absRun2, startAbs2]
  | succ n ih =>
      rw [absRun2_succ, absStep2_ipos2]
      exact Nat.le_trans (shiftHead_le _ _) (by omega)

theorem absRun2_wh_le (M : Machine 2) (T : Nat) (x w : BinStr) :
    ∀ s, (absRun2 s (startAbs2 M x w T)).wh ≤ T + s := by
  intro s
  induction s with
  | zero => simp [absRun2, startAbs2]
  | succ n ih =>
      rw [absRun2_succ, absStep2_wh]
      exact Nat.le_trans (shiftHead_le _ _) (by omega)

theorem absRun2_wh_ge (M : Machine 2) (T : Nat) (x w : BinStr) :
    ∀ s, s ≤ T → T - s ≤ (absRun2 s (startAbs2 M x w T)).wh := by
  intro s
  induction s with
  | zero => intro _; simp [absRun2, startAbs2]
  | succ n ih =>
      intro hs
      rw [absRun2_succ, absStep2_wh]
      have hih := ih (by omega)
      exact Nat.le_trans (by omega : T - (n + 1) ≤ (absRun2 n (startAbs2 M x w T)).wh - 1)
        (shiftHead_ge _ _)

/-! ## Multi-step decode (unconditional) -/

theorem toConfig2_absRun {M : Machine 2} (T : Nat) (x w : BinStr) :
    ∀ (n : Nat), n ≤ T →
      toConfig2 T (absRun2 n (startAbs2 M x w T)) = run M n (paddedStart2 M T x w) := by
  intro n
  induction n with
  | zero =>
      intro _
      show toConfig2 T (startAbs2 M x w T) = run M 0 (paddedStart2 M T x w)
      rw [toConfig2_startAbs]
      rfl
  | succ n ih =>
      intro hn
      have hn' : n ≤ T := by omega
      have hw_le := absRun2_wh_le M T x w n
      have hw_ge := absRun2_wh_ge M T x w n (by omega)
      have h0 : 0 < (absRun2 n (startAbs2 M x w T)).wh := by omega
      have hhi : (absRun2 n (startAbs2 M x w T)).wh < 2 * T := by omega
      rw [absRun2_succ]
      rw [toConfig2_absStep T (absRun2 n (startAbs2 M x w T)) h0 hhi]
      rw [show run M (n + 1) (paddedStart2 M T x w)
            = stepCfg M (run M n (paddedStart2 M T x w)) from rfl]
      rw [ih hn']

/-! ## Stage 2(a): register layout for two input tapes

Layout, in order:
  state         `[0, Q)`
  input head 1  `[Q, Q+(T+1))`
  input head 2  `[Q+(T+1), Q+2(T+1))`
  work cells    `[Q+2(T+1), Q+2(T+1)+(2T+1))`
  work head     `[Q+2(T+1)+(2T+1), Q+2(T+1)+2(2T+1))`
-/

def regCount2 (Q T : Nat) : Nat :=
  Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1)

def enc2At {M : Machine 2} (T : Nat) (A : AbsCfg2 M) (j : Nat) : Bool :=
  if j < M.Q then decide (A.st.val = j)
  else if j < M.Q + (T + 1) then decide (A.ipos1 = (j - M.Q))
  else if j < M.Q + (T + 1) + (T + 1) then
    decide (A.ipos2 = (j - (M.Q + (T + 1))))
  else if j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) then
    A.cells (j - (M.Q + (T + 1) + (T + 1)))
  else if j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1) then
    decide (A.wh = (j - (M.Q + (T + 1) + (T + 1) + (2 * T + 1))))
  else false

def enc2 {M : Machine 2} (T : Nat) (A : AbsCfg2 M) : List Bool :=
  (List.range (regCount2 M.Q T)).map (enc2At T A)

theorem enc2_getD {M : Machine 2} (T : Nat) (A : AbsCfg2 M) (j : Nat)
    (hj : j < regCount2 M.Q T) : (enc2 T A).getD j false = enc2At T A j := by
  unfold enc2
  rw [range_map_getD]
  simp [hj]

/-! Register-index expressions. -/

def stateBit2 (M : Machine 2) (q : Nat) : PPTapeCircuit.Expr := PVNP.PPTapeCircuit.Expr.reg q

def inBit1 (M : Machine 2) (T p : Nat) : PPTapeCircuit.Expr := PVNP.PPTapeCircuit.Expr.reg (M.Q + p)

def inBit2 (M : Machine 2) (T p : Nat) : PPTapeCircuit.Expr := PVNP.PPTapeCircuit.Expr.reg (M.Q + (T + 1) + p)

def cellBit2 (M : Machine 2) (T p : Nat) : PPTapeCircuit.Expr :=
  PVNP.PPTapeCircuit.Expr.reg (M.Q + (T + 1) + (T + 1) + p)

def wheadBit2 (M : Machine 2) (T p : Nat) : PPTapeCircuit.Expr :=
  PVNP.PPTapeCircuit.Expr.reg (M.Q + (T + 1) + (T + 1) + (2 * T + 1) + p)

theorem enc2_stateBit (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (i : Nat) (hi : i < M.Q) :
    (stateBit2 M i).evalV σ (enc2 T A) = decide (i = A.st.val) := by
  show (enc2 T A).getD i false = decide (i = A.st.val)
  rw [enc2_getD T A i (by unfold regCount2; omega)]
  unfold enc2At
  rw [if_pos hi]
  exact decide_eq_comm _ _

theorem enc2_inBit1 (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (p : Nat) (hp : p < T + 1) :
    (inBit1 M T p).evalV σ (enc2 T A) = decide (p = A.ipos1) := by
  show (enc2 T A).getD (M.Q + p) false = decide (p = A.ipos1)
  rw [enc2_getD T A (M.Q + p) (by unfold regCount2; omega)]
  unfold enc2At
  rw [if_neg (by omega), if_pos (by omega)]
  have hidx : M.Q + p - M.Q = p := by omega
  rw [hidx]
  exact decide_eq_comm _ _

theorem enc2_inBit2 (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (p : Nat) (hp : p < T + 1) :
    (inBit2 M T p).evalV σ (enc2 T A) = decide (p = A.ipos2) := by
  show (enc2 T A).getD (M.Q + (T + 1) + p) false = decide (p = A.ipos2)
  rw [enc2_getD T A (M.Q + (T + 1) + p) (by unfold regCount2; omega)]
  unfold enc2At
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hidx : M.Q + (T + 1) + p - (M.Q + (T + 1)) = p := by omega
  rw [hidx]
  exact decide_eq_comm _ _

theorem enc2_cellBit (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (p : Nat) (hp : p < 2 * T + 1) :
    (cellBit2 M T p).evalV σ (enc2 T A) = A.cells p := by
  show (enc2 T A).getD (M.Q + (T + 1) + (T + 1) + p) false = A.cells p
  rw [enc2_getD T A (M.Q + (T + 1) + (T + 1) + p) (by unfold regCount2; omega)]
  unfold enc2At
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem enc2_wheadBit (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (p : Nat) (hp : p < 2 * T + 1) :
    (wheadBit2 M T p).evalV σ (enc2 T A) = decide (p = A.wh) := by
  show (enc2 T A).getD (M.Q + (T + 1) + (T + 1) + (2 * T + 1) + p) false
      = decide (p = A.wh)
  rw [enc2_getD T A (M.Q + (T + 1) + (T + 1) + (2 * T + 1) + p)
        (by unfold regCount2; omega)]
  unfold enc2At
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  have hidx : M.Q + (T + 1) + (T + 1) + (2 * T + 1) + p
        - (M.Q + (T + 1) + (T + 1) + (2 * T + 1)) = p := by omega
  rw [hidx]
  exact decide_eq_comm _ _

#print axioms enc2_getD
#print axioms enc2_inBit1
#print axioms enc2_inBit2
#print axioms enc2_cellBit
#print axioms enc2_wheadBit

#print axioms absRun2_ipos1_le
#print axioms absRun2_wh_le
#print axioms absRun2_wh_ge
#print axioms toConfig2_absStep
#print axioms toConfig2_startAbs
#print axioms toConfig2_absRun

end PPTwoTape
end PVNP
