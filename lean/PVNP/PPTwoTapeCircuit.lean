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

set_option maxRecDepth 10000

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

/-! ## Stage 2(b): read gadgets and the input-pair mux

The external input is the concatenation `x ++ w`: tape-1 bit `p` is
`Expr.inp p`, tape-2 bit `p` is `Expr.inp (n1 + p)` where `n1 = x.length`.
-/

def absRead1 {M : Machine 2} (A : AbsCfg2 M) : Option Bool :=
  absInputRead A.x1 A.ipos1

def absRead2 {M : Machine 2} (A : AbsCfg2 M) : Option Bool :=
  absInputRead A.x2 A.ipos2

def readNone1Expr (M : Machine 2) (T n : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit1 M T) (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p)))

def readTrue1Expr (M : Machine 2) (T n : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit1 M T)
    (fun p => if p < n then PPTapeCircuit.Expr.inp p else PPTapeCircuit.Expr.cf false)

def readNone2Expr (M : Machine 2) (T n : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit2 M T) (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p)))

def readTrue2Expr (M : Machine 2) (T off n : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit2 M T)
    (fun p => if p < n then PPTapeCircuit.Expr.inp (off + p) else PPTapeCircuit.Expr.cf false)

def cellAtHead2Expr (M : Machine 2) (T : Nat) : PPTapeCircuit.Expr :=
  selExpr (2 * T + 1) (wheadBit2 M T) (cellBit2 M T)

theorem eval_readNone1 (M : Machine 2) (T n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hipos : A.ipos1 < T + 1) :
    (readNone1Expr M T n).evalV σ (enc2 T A) = decide (n ≤ A.ipos1) := by
  unfold readNone1Expr
  rw [selExpr_eval (T + 1) (inBit1 M T)
        (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p)))
        σ (enc2 T A) A.ipos1 hipos (fun i hi => enc2_inBit1 M T A σ i hi)]
  rfl

theorem eval_readTrue1 (M : Machine 2) (T n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hipos : A.ipos1 < T + 1) :
    (readTrue1Expr M T n).evalV σ (enc2 T A)
      = (if A.ipos1 < n then σ A.ipos1 else false) := by
  unfold readTrue1Expr
  rw [selExpr_eval (T + 1) (inBit1 M T)
        (fun p => if p < n then PPTapeCircuit.Expr.inp p else PPTapeCircuit.Expr.cf false)
        σ (enc2 T A) A.ipos1 hipos (fun i hi => enc2_inBit1 M T A σ i hi)]
  by_cases h : A.ipos1 < n <;> simp [h, PPTapeCircuit.Expr.evalV]

theorem eval_readNone2 (M : Machine 2) (T n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hipos : A.ipos2 < T + 1) :
    (readNone2Expr M T n).evalV σ (enc2 T A) = decide (n ≤ A.ipos2) := by
  unfold readNone2Expr
  rw [selExpr_eval (T + 1) (inBit2 M T)
        (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p)))
        σ (enc2 T A) A.ipos2 hipos (fun i hi => enc2_inBit2 M T A σ i hi)]
  rfl

theorem eval_readTrue2 (M : Machine 2) (T off n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hipos : A.ipos2 < T + 1) :
    (readTrue2Expr M T off n).evalV σ (enc2 T A)
      = (if A.ipos2 < n then σ (off + A.ipos2) else false) := by
  unfold readTrue2Expr
  rw [selExpr_eval (T + 1) (inBit2 M T)
        (fun p => if p < n then PPTapeCircuit.Expr.inp (off + p)
                  else PPTapeCircuit.Expr.cf false)
        σ (enc2 T A) A.ipos2 hipos (fun i hi => enc2_inBit2 M T A σ i hi)]
  by_cases h : A.ipos2 < n <;> simp [h, PPTapeCircuit.Expr.evalV]

theorem eval_cellAtHead2 (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hwh : A.wh < 2 * T + 1) :
    (cellAtHead2Expr M T).evalV σ (enc2 T A) = A.cells A.wh := by
  unfold cellAtHead2Expr
  rw [selExpr_eval (2 * T + 1) (wheadBit2 M T) (cellBit2 M T)
        σ (enc2 T A) A.wh hwh (fun i hi => enc2_wheadBit M T A σ i hi)]
  rw [enc2_cellBit M T A σ A.wh hwh]

/-! Read muxes for each tape and for the pair. -/

def readMux1Expr (M : Machine 2) (T n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) : PPTapeCircuit.Expr :=
  muxE (readNone1Expr M T n) (f none)
    (muxE (readTrue1Expr M T n) (f (some true)) (f (some false)))

def readMux2Expr (M : Machine 2) (T off n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) : PPTapeCircuit.Expr :=
  muxE (readNone2Expr M T n) (f none)
    (muxE (readTrue2Expr M T off n) (f (some true)) (f (some false)))

def cellMux2 (M : Machine 2) (T : Nat)
    (f : Bool → PPTapeCircuit.Expr) : PPTapeCircuit.Expr :=
  muxE (cellAtHead2Expr M T) (f true) (f false)

def readPairMux (M : Machine 2) (T n1 n2 : Nat)
    (f : Option Bool → Option Bool → PPTapeCircuit.Expr) : PPTapeCircuit.Expr :=
  readMux1Expr M T n1 (fun r1 => readMux2Expr M T n1 n2 (fun r2 => f r1 r2))

theorem absInputRead_sel (x : BinStr) (pos off n : Nat) (σ : Nat → Bool)
    (hσ : ∀ i, i < n → σ (off + i) = x.getD i false) (hn : n = x.length) :
    absInputRead x pos
      = (if decide (n ≤ pos) then none
         else if (if pos < n then σ (off + pos) else false) then some true
         else some false) := by
  unfold absInputRead
  rw [← hn]
  by_cases h : pos < n
  · have hnle : ¬ (n ≤ pos) := by omega
    have hs : σ (off + pos) = x.getD pos false := hσ pos h
    simp [h, hnle, hs, some_if_bool]
  · have hge : n ≤ pos := by omega
    simp [h, hge]

theorem absRead1_sel (M : Machine 2) (n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hσ : ∀ i, i < n → σ i = A.x1.getD i false) (hn : n = A.x1.length) :
    absRead1 A
      = (if decide (n ≤ A.ipos1) then none
         else if (if A.ipos1 < n then σ A.ipos1 else false) then some true
         else some false) := by
  unfold absRead1
  have := absInputRead_sel A.x1 A.ipos1 0 n σ (fun i hi => by simpa using hσ i hi) hn
  simpa using this

theorem absRead2_sel (M : Machine 2) (off n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hσ : ∀ i, i < n → σ (off + i) = A.x2.getD i false) (hn : n = A.x2.length) :
    absRead2 A
      = (if decide (n ≤ A.ipos2) then none
         else if (if A.ipos2 < n then σ (off + A.ipos2) else false) then some true
         else some false) := by
  unfold absRead2
  exact absInputRead_sel A.x2 A.ipos2 off n σ hσ hn

theorem readMux1_eval (M : Machine 2) (T n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (f : Option Bool → PPTapeCircuit.Expr)
    (hσ : ∀ i, i < n → σ i = A.x1.getD i false) (hn : n = A.x1.length)
    (hipos : A.ipos1 < T + 1) :
    (readMux1Expr M T n f).evalV σ (enc2 T A) = (f (absRead1 A)).evalV σ (enc2 T A) := by
  unfold readMux1Expr
  rw [evalV_mux, eval_readNone1 M T n A σ hipos, evalV_mux,
      eval_readTrue1 M T n A σ hipos]
  rw [absRead1_sel M n A σ hσ hn]
  by_cases h1 : decide (n ≤ A.ipos1) = true
  · simp [h1]
  · by_cases h2 : (if A.ipos1 < n then σ A.ipos1 else false) = true
    · simp [h1, h2]
    · simp [h1, h2]

theorem readMux2_eval (M : Machine 2) (T off n : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (f : Option Bool → PPTapeCircuit.Expr)
    (hσ : ∀ i, i < n → σ (off + i) = A.x2.getD i false) (hn : n = A.x2.length)
    (hipos : A.ipos2 < T + 1) :
    (readMux2Expr M T off n f).evalV σ (enc2 T A)
      = (f (absRead2 A)).evalV σ (enc2 T A) := by
  unfold readMux2Expr
  rw [evalV_mux, eval_readNone2 M T n A σ hipos, evalV_mux,
      eval_readTrue2 M T off n A σ hipos]
  rw [absRead2_sel M off n A σ hσ hn]
  by_cases h1 : decide (n ≤ A.ipos2) = true
  · simp [h1]
  · by_cases h2 : (if A.ipos2 < n then σ (off + A.ipos2) else false) = true
    · simp [h1, h2]
    · simp [h1, h2]

theorem readPairMux_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (f : Option Bool → Option Bool → PPTapeCircuit.Expr)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) :
    (readPairMux M T n1 n2 f).evalV σ (enc2 T A)
      = (f (absRead1 A) (absRead2 A)).evalV σ (enc2 T A) := by
  unfold readPairMux
  rw [readMux1_eval M T n1 A σ
        (fun r1 => readMux2Expr M T n1 n2 (fun r2 => f r1 r2)) hσ1 hn1 hip1]
  rw [readMux2_eval M T n1 n2 A σ (fun r2 => f (absRead1 A) r2) hσ2 hn2 hip2]

theorem cellMux2_eval (M : Machine 2) (T : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (f : Bool → PPTapeCircuit.Expr) (hwh : A.wh < 2 * T + 1) :
    (cellMux2 M T f).evalV σ (enc2 T A) = (f (absCell2 A)).evalV σ (enc2 T A) := by
  unfold cellMux2 absCell2
  rw [evalV_mux, eval_cellAtHead2 M T A σ hwh]
  cases A.cells A.wh <;> rfl

/-! The transition mux over the pair of input symbols. -/

def transMux2 (M : Machine 2) (T n1 n2 : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Option Bool → Bool → PPTapeCircuit.Expr) :
    PPTapeCircuit.Expr :=
  selExpr M.Q (stateBit2 M) (fun q =>
    if hq : q < M.Q then
      readPairMux M T n1 n2 (fun r1 r2 =>
        cellMux2 M T (fun w => mk ⟨q, hq⟩ r1 r2 w))
    else PPTapeCircuit.Expr.cf false)

theorem transMux2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool)
    (mk : (q : Fin M.Q) → Option Bool → Option Bool → Bool → PPTapeCircuit.Expr)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1)
    (hwh : A.wh < 2 * T + 1) :
    (transMux2 M T n1 n2 mk).evalV σ (enc2 T A)
      = (mk A.st (absRead1 A) (absRead2 A) (absCell2 A)).evalV σ (enc2 T A) := by
  unfold transMux2
  rw [selExpr_eval M.Q (stateBit2 M)
        (fun q => if hq : q < M.Q then
            readPairMux M T n1 n2 (fun r1 r2 =>
              cellMux2 M T (fun w => mk ⟨q, hq⟩ r1 r2 w))
          else PPTapeCircuit.Expr.cf false)
        σ (enc2 T A) A.st.val A.st.isLt
        (fun i hi => enc2_stateBit M T A σ i hi)]
  rw [dif_pos A.st.isLt]
  rw [readPairMux_eval M T n1 n2 A σ
        (fun r1 r2 => cellMux2 M T (fun w => mk A.st r1 r2 w)) hσ1 hσ2 hn1 hn2 hip1 hip2]
  rw [cellMux2_eval M T A σ (fun w => mk A.st (absRead1 A) (absRead2 A) w) hwh]

/-! Input-direction and head-update expressions (evaluated in Stage 2(c)). -/

def inputDir1Expr (M : Machine 2) (T n1 n2 : Nat) (d : Dir) : PPTapeCircuit.Expr :=
  transMux2 M T n1 n2
    (fun q r1 r2 w =>
      PPTapeCircuit.Expr.cf (decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.2 0 = d)))

def inputDir2Expr (M : Machine 2) (T n1 n2 : Nat) (d : Dir) : PPTapeCircuit.Expr :=
  transMux2 M T n1 n2
    (fun q r1 r2 w =>
      PPTapeCircuit.Expr.cf (decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.2 1 = d)))

def nextInHead1Expr (M : Machine 2) (T n1 n2 : Nat) (p' : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit1 M T)
    (fun h => targetExpr (inputDir1Expr M T n1 n2) p' h)

def nextInHead2Expr (M : Machine 2) (T n1 n2 : Nat) (p' : Nat) : PPTapeCircuit.Expr :=
  selExpr (T + 1) (inBit2 M T)
    (fun h => targetExpr (inputDir2Expr M T n1 n2) p' h)

/-! ## Stage 2(c): the step gadget

Abs-step projections using `absRead1`/`absRead2` (definitionally the reads used
by `absStep2`). -/

theorem absStep2_st {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).st =
      (M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A) (absCell2 A)).1 := rfl

theorem absStep2_cells {M : Machine 2} (A : AbsCfg2 M) (p : Nat) :
    (absStep2 A).cells p =
      (if p = A.wh then
        (M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A) (absCell2 A)).2.1
       else A.cells p) := rfl

theorem absStep2_ipos1_r {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).ipos1 =
      shiftHead A.ipos1
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.2 0) := rfl

theorem absStep2_ipos2_r {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).ipos2 =
      shiftHead A.ipos2
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.2 1) := rfl

theorem absStep2_wh_r {M : Machine 2} (A : AbsCfg2 M) :
    (absStep2 A).wh =
      shiftHead A.wh
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.1) := rfl

def nextStateExpr2 (M : Machine 2) (T n1 n2 : Nat) (q' : Fin M.Q) :
    PPTapeCircuit.Expr :=
  transMux2 M T n1 n2
    (fun q r1 r2 w =>
      PPTapeCircuit.Expr.cf
        (decide ((M.step q (fun i => if i = 0 then r1 else r2) w).1 = q')))

def writeExpr2 (M : Machine 2) (T n1 n2 : Nat) : PPTapeCircuit.Expr :=
  transMux2 M T n1 n2
    (fun q r1 r2 w =>
      PPTapeCircuit.Expr.cf ((M.step q (fun i => if i = 0 then r1 else r2) w).2.1))

def workDirExpr2 (M : Machine 2) (T n1 n2 : Nat) (d : Dir) : PPTapeCircuit.Expr :=
  transMux2 M T n1 n2
    (fun q r1 r2 w =>
      PPTapeCircuit.Expr.cf
        (decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.1 = d)))

def nextCellExpr2 (M : Machine 2) (T n1 n2 : Nat) (p : Nat) : PPTapeCircuit.Expr :=
  muxE (wheadBit2 M T p) (writeExpr2 M T n1 n2) (cellBit2 M T p)

def nextWHeadExpr2 (M : Machine 2) (T n1 n2 : Nat) (p' : Nat) : PPTapeCircuit.Expr :=
  selExpr (2 * T + 1) (wheadBit2 M T)
    (fun h => targetExpr (workDirExpr2 M T n1 n2) p' h)

theorem nextState2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (q' : Fin M.Q)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextStateExpr2 M T n1 n2 q').evalV σ (enc2 T A) = decide ((absStep2 A).st = q') := by
  unfold nextStateExpr2
  rw [transMux2_eval M T n1 n2 A σ _ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
  rw [absStep2_st]
  rfl

theorem write2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (writeExpr2 M T n1 n2).evalV σ (enc2 T A)
      = (M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A) (absCell2 A)).2.1 := by
  unfold writeExpr2
  rw [transMux2_eval M T n1 n2 A σ _ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
  rfl

theorem workDir2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (d : Dir)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (workDirExpr2 M T n1 n2 d).evalV σ (enc2 T A)
      = decide ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.1 = d) := by
  unfold workDirExpr2
  rw [transMux2_eval M T n1 n2 A σ _ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
  rfl

theorem inputDir1_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (d : Dir)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (inputDir1Expr M T n1 n2 d).evalV σ (enc2 T A)
      = decide ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.2 0 = d) := by
  unfold inputDir1Expr
  rw [transMux2_eval M T n1 n2 A σ _ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
  rfl

theorem inputDir2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (d : Dir)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (inputDir2Expr M T n1 n2 d).evalV σ (enc2 T A)
      = decide ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.2 1 = d) := by
  unfold inputDir2Expr
  rw [transMux2_eval M T n1 n2 A σ _ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
  rfl

theorem nextCell2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (p : Nat) (hp : p < 2 * T + 1)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextCellExpr2 M T n1 n2 p).evalV σ (enc2 T A) = (absStep2 A).cells p := by
  unfold nextCellExpr2
  rw [evalV_mux, enc2_wheadBit M T A σ p hp,
      write2_eval M T n1 n2 A σ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh,
      enc2_cellBit M T A σ p hp, absStep2_cells]
  by_cases h : p = A.wh <;> simp [h]

theorem nextWHead2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (p' : Nat) (hp' : p' < 2 * T + 1)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextWHeadExpr2 M T n1 n2 p').evalV σ (enc2 T A) = decide ((absStep2 A).wh = p') := by
  unfold nextWHeadExpr2
  rw [selExpr_eval (2 * T + 1) (wheadBit2 M T)
        (fun h => targetExpr (workDirExpr2 M T n1 n2) p' h) σ (enc2 T A) A.wh hwh
        (fun i hi => enc2_wheadBit M T A σ i hi)]
  rw [targetExpr_eval (workDirExpr2 M T n1 n2) σ (enc2 T A) p' A.wh
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.1)
        (fun d => workDir2_eval M T n1 n2 A σ d hσ1 hσ2 hn1 hn2 hip1 hip2 hwh)]
  rw [absStep2_wh_r]

theorem nextInHead1_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (p' : Nat) (hp' : p' < T + 1)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextInHead1Expr M T n1 n2 p').evalV σ (enc2 T A) = decide ((absStep2 A).ipos1 = p') := by
  unfold nextInHead1Expr
  rw [selExpr_eval (T + 1) (inBit1 M T)
        (fun h => targetExpr (inputDir1Expr M T n1 n2) p' h) σ (enc2 T A) A.ipos1 hip1
        (fun i hi => enc2_inBit1 M T A σ i hi)]
  rw [targetExpr_eval (inputDir1Expr M T n1 n2) σ (enc2 T A) p' A.ipos1
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.2 0)
        (fun d => inputDir1_eval M T n1 n2 A σ d hσ1 hσ2 hn1 hn2 hip1 hip2 hwh)]
  rw [absStep2_ipos1_r]

theorem nextInHead2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M)
    (σ : Nat → Bool) (p' : Nat) (hp' : p' < T + 1)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1) :
    (nextInHead2Expr M T n1 n2 p').evalV σ (enc2 T A) = decide ((absStep2 A).ipos2 = p') := by
  unfold nextInHead2Expr
  rw [selExpr_eval (T + 1) (inBit2 M T)
        (fun h => targetExpr (inputDir2Expr M T n1 n2) p' h) σ (enc2 T A) A.ipos2 hip2
        (fun i hi => enc2_inBit2 M T A σ i hi)]
  rw [targetExpr_eval (inputDir2Expr M T n1 n2) σ (enc2 T A) p' A.ipos2
        ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
            (absCell2 A)).2.2.2 1)
        (fun d => inputDir2_eval M T n1 n2 A σ d hσ1 hσ2 hn1 hn2 hip1 hip2 hwh)]
  rw [absStep2_ipos2_r]

def stepAt2Expr (M : Machine 2) (T n1 n2 : Nat) (j : Nat) : PPTapeCircuit.Expr :=
  if h : j < M.Q then nextStateExpr2 M T n1 n2 ⟨j, h⟩
  else if j < M.Q + (T + 1) then nextInHead1Expr M T n1 n2 (j - M.Q)
  else if j < M.Q + (T + 1) + (T + 1) then
    nextInHead2Expr M T n1 n2 (j - (M.Q + (T + 1)))
  else if j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) then
    nextCellExpr2 M T n1 n2 (j - (M.Q + (T + 1) + (T + 1)))
  else if j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1) then
    nextWHeadExpr2 M T n1 n2 (j - (M.Q + (T + 1) + (T + 1) + (2 * T + 1)))
  else PPTapeCircuit.Expr.cf false

def stepVec2Expr (M : Machine 2) (T n1 n2 : Nat) : List PPTapeCircuit.Expr :=
  (List.range (regCount2 M.Q T)).map (stepAt2Expr M T n1 n2)

theorem stepAt2_eval (M : Machine 2) (T n1 n2 : Nat) (A : AbsCfg2 M) (σ : Nat → Bool)
    (hσ1 : ∀ i, i < n1 → σ i = A.x1.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = A.x2.getD i false)
    (hn1 : n1 = A.x1.length) (hn2 : n2 = A.x2.length)
    (hip1 : A.ipos1 < T + 1) (hip2 : A.ipos2 < T + 1) (hwh : A.wh < 2 * T + 1)
    (j : Nat) (hj : j < regCount2 M.Q T) :
    (stepAt2Expr M T n1 n2 j).evalV σ (enc2 T A) = enc2At T (absStep2 A) j := by
  have hj' : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1) := by
    simpa [regCount2] using hj
  unfold stepAt2Expr enc2At
  by_cases h1 : j < M.Q
  · rw [dif_pos h1, if_pos h1]
    rw [nextState2_eval M T n1 n2 A σ ⟨j, h1⟩ hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
    exact decide_fin_eq (absStep2 A).st j h1
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2, if_pos h2]
      rw [nextInHead1_eval M T n1 n2 A σ (j - M.Q) (by omega)
            hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (T + 1)
      · rw [if_pos h3, if_pos h3]
        rw [nextInHead2_eval M T n1 n2 A σ (j - (M.Q + (T + 1))) (by omega)
              hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
      · rw [if_neg h3, if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1)
        · rw [if_pos h4, if_pos h4]
          rw [nextCell2_eval M T n1 n2 A σ (j - (M.Q + (T + 1) + (T + 1))) (by omega)
                hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
        · rw [if_neg h4, if_neg h4]
          by_cases h5 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1)
          · rw [if_pos h5, if_pos h5]
            rw [nextWHead2_eval M T n1 n2 A σ
                  (j - (M.Q + (T + 1) + (T + 1) + (2 * T + 1))) (by omega)
                  hσ1 hσ2 hn1 hn2 hip1 hip2 hwh]
          · rw [if_neg h5, if_neg h5]
            omega

/-! Register-bound lemmas for the two-tape step gadget. -/

theorem stateBit2_regsBelow (M : Machine 2) (T : Nat) (q : Nat) (hq : q < M.Q) :
    (stateBit2 M q).RegsBelow (regCount2 M.Q T) := by
  show q < regCount2 M.Q T
  unfold regCount2; omega

theorem inBit1_regsBelow (M : Machine 2) (T : Nat) (p : Nat) (hp : p < T + 1) :
    (inBit1 M T p).RegsBelow (regCount2 M.Q T) := by
  show M.Q + p < regCount2 M.Q T
  unfold regCount2; omega

theorem inBit2_regsBelow (M : Machine 2) (T : Nat) (p : Nat) (hp : p < T + 1) :
    (inBit2 M T p).RegsBelow (regCount2 M.Q T) := by
  show M.Q + (T + 1) + p < regCount2 M.Q T
  unfold regCount2; omega

theorem cellBit2_regsBelow (M : Machine 2) (T : Nat) (p : Nat) (hp : p < 2 * T + 1) :
    (cellBit2 M T p).RegsBelow (regCount2 M.Q T) := by
  show M.Q + (T + 1) + (T + 1) + p < regCount2 M.Q T
  unfold regCount2; omega

theorem wheadBit2_regsBelow (M : Machine 2) (T : Nat) (p : Nat) (hp : p < 2 * T + 1) :
    (wheadBit2 M T p).RegsBelow (regCount2 M.Q T) := by
  show M.Q + (T + 1) + (T + 1) + (2 * T + 1) + p < regCount2 M.Q T
  unfold regCount2; omega

theorem readNone1_regsBelow (M : Machine 2) (T n : Nat) :
    (readNone1Expr M T n).RegsBelow (regCount2 M.Q T) := by
  unfold readNone1Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit1_regsBelow M T i hi
  · intro i hi; trivial

theorem readTrue1_regsBelow (M : Machine 2) (T n : Nat) :
    (readTrue1Expr M T n).RegsBelow (regCount2 M.Q T) := by
  unfold readTrue1Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit1_regsBelow M T i hi
  · intro i hi; by_cases h : i < n <;> simp [h, PPTapeCircuit.Expr.RegsBelow]

theorem readNone2_regsBelow (M : Machine 2) (T n : Nat) :
    (readNone2Expr M T n).RegsBelow (regCount2 M.Q T) := by
  unfold readNone2Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit2_regsBelow M T i hi
  · intro i hi; trivial

theorem readTrue2_regsBelow (M : Machine 2) (T off n : Nat) :
    (readTrue2Expr M T off n).RegsBelow (regCount2 M.Q T) := by
  unfold readTrue2Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit2_regsBelow M T i hi
  · intro i hi; by_cases h : i < n <;> simp [h, PPTapeCircuit.Expr.RegsBelow]

theorem cellAtHead2_regsBelow (M : Machine 2) (T : Nat) :
    (cellAtHead2Expr M T).RegsBelow (regCount2 M.Q T) := by
  unfold cellAtHead2Expr
  apply selExpr_regsBelow
  · intro i hi; exact wheadBit2_regsBelow M T i hi
  · intro i hi; exact cellBit2_regsBelow M T i hi

theorem readMux1_regsBelow (M : Machine 2) (T n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr)
    (hf : ∀ x, (f x).RegsBelow (regCount2 M.Q T)) :
    (readMux1Expr M T n f).RegsBelow (regCount2 M.Q T) := by
  unfold readMux1Expr
  exact muxE_regsBelow (readNone1_regsBelow M T n) (hf none)
    (muxE_regsBelow (readTrue1_regsBelow M T n) (hf (some true)) (hf (some false)))

theorem readMux2_regsBelow (M : Machine 2) (T off n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr)
    (hf : ∀ x, (f x).RegsBelow (regCount2 M.Q T)) :
    (readMux2Expr M T off n f).RegsBelow (regCount2 M.Q T) := by
  unfold readMux2Expr
  exact muxE_regsBelow (readNone2_regsBelow M T n) (hf none)
    (muxE_regsBelow (readTrue2_regsBelow M T off n) (hf (some true)) (hf (some false)))

theorem cellMux2_regsBelow (M : Machine 2) (T : Nat)
    (f : Bool → PPTapeCircuit.Expr)
    (hf : ∀ b, (f b).RegsBelow (regCount2 M.Q T)) :
    (cellMux2 M T f).RegsBelow (regCount2 M.Q T) := by
  unfold cellMux2
  exact muxE_regsBelow (cellAtHead2_regsBelow M T) (hf true) (hf false)

theorem readPairMux_regsBelow (M : Machine 2) (T n1 n2 : Nat)
    (f : Option Bool → Option Bool → PPTapeCircuit.Expr)
    (hf : ∀ r1 r2, (f r1 r2).RegsBelow (regCount2 M.Q T)) :
    (readPairMux M T n1 n2 f).RegsBelow (regCount2 M.Q T) := by
  unfold readPairMux
  exact readMux1_regsBelow M T n1 (fun r1 => readMux2Expr M T n1 n2 (fun r2 => f r1 r2))
    (fun r1 => readMux2_regsBelow M T n1 n2 (fun r2 => f r1 r2) (fun r2 => hf r1 r2))

theorem transMux2_regsBelow (M : Machine 2) (T n1 n2 : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Option Bool → Bool → PPTapeCircuit.Expr)
    (hmk : ∀ q r1 r2 w, (mk q r1 r2 w).RegsBelow (regCount2 M.Q T)) :
    (transMux2 M T n1 n2 mk).RegsBelow (regCount2 M.Q T) := by
  unfold transMux2
  apply selExpr_regsBelow
  · intro i hi; exact stateBit2_regsBelow M T i hi
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]
      apply readPairMux_regsBelow
      intro r1 r2
      apply cellMux2_regsBelow
      intro w
      exact hmk ⟨i, hq⟩ r1 r2 w
    · rw [dif_neg hq]; trivial

theorem targetExpr_regsBelow2 (M : Machine 2) (T : Nat)
    (de : Dir → PPTapeCircuit.Expr) (p' h : Nat)
    (hde : ∀ d, (de d).RegsBelow (regCount2 M.Q T)) :
    (targetExpr de p' h).RegsBelow (regCount2 M.Q T) := by
  unfold targetExpr
  exact ⟨⟨trivial, hde Dir.N⟩,
    ⟨⟨trivial, hde Dir.R⟩, ⟨trivial, hde Dir.L⟩⟩⟩

theorem nextState2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (q' : Fin M.Q) :
    (nextStateExpr2 M T n1 n2 q').RegsBelow (regCount2 M.Q T) := by
  unfold nextStateExpr2
  exact transMux2_regsBelow M T n1 n2 _ (fun q r1 r2 w => trivial)

theorem write2_regsBelow (M : Machine 2) (T n1 n2 : Nat) :
    (writeExpr2 M T n1 n2).RegsBelow (regCount2 M.Q T) := by
  unfold writeExpr2
  exact transMux2_regsBelow M T n1 n2 _ (fun q r1 r2 w => trivial)

theorem workDir2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (workDirExpr2 M T n1 n2 d).RegsBelow (regCount2 M.Q T) := by
  unfold workDirExpr2
  exact transMux2_regsBelow M T n1 n2 _ (fun q r1 r2 w => trivial)

theorem inputDir1_regsBelow (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (inputDir1Expr M T n1 n2 d).RegsBelow (regCount2 M.Q T) := by
  unfold inputDir1Expr
  exact transMux2_regsBelow M T n1 n2 _ (fun q r1 r2 w => trivial)

theorem inputDir2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (inputDir2Expr M T n1 n2 d).RegsBelow (regCount2 M.Q T) := by
  unfold inputDir2Expr
  exact transMux2_regsBelow M T n1 n2 _ (fun q r1 r2 w => trivial)

theorem nextCell2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (p : Nat)
    (hp : p < 2 * T + 1) :
    (nextCellExpr2 M T n1 n2 p).RegsBelow (regCount2 M.Q T) := by
  unfold nextCellExpr2
  exact muxE_regsBelow (wheadBit2_regsBelow M T p hp) (write2_regsBelow M T n1 n2)
    (cellBit2_regsBelow M T p hp)

theorem nextWHead2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (p' : Nat)
    (hp' : p' < 2 * T + 1) :
    (nextWHeadExpr2 M T n1 n2 p').RegsBelow (regCount2 M.Q T) := by
  unfold nextWHeadExpr2
  apply selExpr_regsBelow
  · intro i hi; exact wheadBit2_regsBelow M T i hi
  · intro i hi
    exact targetExpr_regsBelow2 M T (workDirExpr2 M T n1 n2) p' i
      (fun d => workDir2_regsBelow M T n1 n2 d)

theorem nextInHead1_regsBelow (M : Machine 2) (T n1 n2 : Nat) (p' : Nat)
    (hp' : p' < T + 1) :
    (nextInHead1Expr M T n1 n2 p').RegsBelow (regCount2 M.Q T) := by
  unfold nextInHead1Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit1_regsBelow M T i hi
  · intro i hi
    exact targetExpr_regsBelow2 M T (inputDir1Expr M T n1 n2) p' i
      (fun d => inputDir1_regsBelow M T n1 n2 d)

theorem nextInHead2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (p' : Nat)
    (hp' : p' < T + 1) :
    (nextInHead2Expr M T n1 n2 p').RegsBelow (regCount2 M.Q T) := by
  unfold nextInHead2Expr
  apply selExpr_regsBelow
  · intro i hi; exact inBit2_regsBelow M T i hi
  · intro i hi
    exact targetExpr_regsBelow2 M T (inputDir2Expr M T n1 n2) p' i
      (fun d => inputDir2_regsBelow M T n1 n2 d)

theorem stepAt2_regsBelow (M : Machine 2) (T n1 n2 : Nat) (j : Nat)
    (hj : j < regCount2 M.Q T) :
    (stepAt2Expr M T n1 n2 j).RegsBelow (regCount2 M.Q T) := by
  unfold stepAt2Expr
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]; exact nextState2_regsBelow M T n1 n2 ⟨j, h1⟩
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]; exact nextInHead1_regsBelow M T n1 n2 (j - M.Q) (by omega)
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (T + 1)
      · rw [if_pos h3]
        exact nextInHead2_regsBelow M T n1 n2 (j - (M.Q + (T + 1))) (by omega)
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1)
        · rw [if_pos h4]
          exact nextCell2_regsBelow M T n1 n2 (j - (M.Q + (T + 1) + (T + 1))) (by omega)
        · rw [if_neg h4]
          by_cases h5 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1)
          · rw [if_pos h5]
            exact nextWHead2_regsBelow M T n1 n2
              (j - (M.Q + (T + 1) + (T + 1) + (2 * T + 1))) (by omega)
          · rw [if_neg h5]; trivial

theorem stepVec2_regsBelow (M : Machine 2) (T n1 n2 : Nat) :
    ∀ e ∈ stepVec2Expr M T n1 n2, e.RegsBelow (regCount2 M.Q T) := by
  intro e he
  unfold stepVec2Expr at he
  rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
  exact stepAt2_regsBelow M T n1 n2 j (List.mem_range.mp hj)

theorem stepVec2_subEnv (M : Machine 2) (T n1 n2 : Nat) (env : List Nat) (k : Nat)
    (henvok : ∀ j, j < regCount2 M.Q T → ∃ r, env[j]? = some r ∧ r < k) :
    ∀ e ∈ stepVec2Expr M T n1 n2, e.SubEnv env k := by
  intro e he
  exact regsBelow_subEnv (stepVec2_regsBelow M T n1 n2 e he) henvok

/-! External-input bounds (`HasInpLt`) for the two-tape step gadget.

Tape 1's bits occupy external positions `[0, n1)` and tape 2's bits
`[n1, n1+n2)`, hence the two hypotheses `n1 ≤ b` and `n1+n2 ≤ b`. -/

theorem stateBit2_hasInpLt (M : Machine 2) (T b q : Nat) :
    HasInpLt (stateBit2 M q) b := by
  intro i hi; simp [stateBit2, PPTapeCircuit.Expr.HasInp] at hi

theorem inBit1_hasInpLt (M : Machine 2) (T b p : Nat) :
    HasInpLt (inBit1 M T p) b := by
  intro i hi; simp [inBit1, PPTapeCircuit.Expr.HasInp] at hi

theorem inBit2_hasInpLt (M : Machine 2) (T b p : Nat) :
    HasInpLt (inBit2 M T p) b := by
  intro i hi; simp [inBit2, PPTapeCircuit.Expr.HasInp] at hi

theorem cellBit2_hasInpLt (M : Machine 2) (T b p : Nat) :
    HasInpLt (cellBit2 M T p) b := by
  intro i hi; simp [cellBit2, PPTapeCircuit.Expr.HasInp] at hi

theorem wheadBit2_hasInpLt (M : Machine 2) (T b p : Nat) :
    HasInpLt (wheadBit2 M T p) b := by
  intro i hi; simp [wheadBit2, PPTapeCircuit.Expr.HasInp] at hi

theorem readNone1_hasInpLt (M : Machine 2) (T n b : Nat) :
    HasInpLt (readNone1Expr M T n) b := by
  unfold readNone1Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit1_hasInpLt M T b i
  · intro i hi j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem readTrue1_hasInpLt (M : Machine 2) (T n b : Nat) (hb : n ≤ b) :
    HasInpLt (readTrue1Expr M T n) b := by
  unfold readTrue1Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit1_hasInpLt M T b i
  · intro i hi
    by_cases h : i < n
    · rw [if_pos h]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj; omega
    · rw [if_neg h]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem readNone2_hasInpLt (M : Machine 2) (T n b : Nat) :
    HasInpLt (readNone2Expr M T n) b := by
  unfold readNone2Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit2_hasInpLt M T b i
  · intro i hi j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem readTrue2_hasInpLt (M : Machine 2) (T off n b : Nat) (hb : off + n ≤ b) :
    HasInpLt (readTrue2Expr M T off n) b := by
  unfold readTrue2Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit2_hasInpLt M T b i
  · intro i hi
    by_cases h : i < n
    · rw [if_pos h]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj; omega
    · rw [if_neg h]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem cellAtHead2_hasInpLt (M : Machine 2) (T b : Nat) :
    HasInpLt (cellAtHead2Expr M T) b := by
  unfold cellAtHead2Expr
  apply selExpr_hasInpLt
  · intro i hi; exact wheadBit2_hasInpLt M T b i
  · intro i hi; exact cellBit2_hasInpLt M T b i

theorem readMux1_hasInpLt (M : Machine 2) (T n b : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) (hb : n ≤ b)
    (hf : ∀ x, HasInpLt (f x) b) : HasInpLt (readMux1Expr M T n f) b := by
  unfold readMux1Expr
  exact muxE_hasInpLt (readNone1_hasInpLt M T n b) (hf none)
    (muxE_hasInpLt (readTrue1_hasInpLt M T n b hb) (hf (some true)) (hf (some false)))

theorem readMux2_hasInpLt (M : Machine 2) (T off n b : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) (hb : off + n ≤ b)
    (hf : ∀ x, HasInpLt (f x) b) : HasInpLt (readMux2Expr M T off n f) b := by
  unfold readMux2Expr
  exact muxE_hasInpLt (readNone2_hasInpLt M T n b) (hf none)
    (muxE_hasInpLt (readTrue2_hasInpLt M T off n b hb) (hf (some true)) (hf (some false)))

theorem cellMux2_hasInpLt (M : Machine 2) (T b : Nat)
    (f : Bool → PPTapeCircuit.Expr) (hf : ∀ x, HasInpLt (f x) b) :
    HasInpLt (cellMux2 M T f) b := by
  unfold cellMux2
  exact muxE_hasInpLt (cellAtHead2_hasInpLt M T b) (hf true) (hf false)

theorem readPairMux_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (f : Option Bool → Option Bool → PPTapeCircuit.Expr)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b)
    (hf : ∀ r1 r2, HasInpLt (f r1 r2) b) :
    HasInpLt (readPairMux M T n1 n2 f) b := by
  unfold readPairMux
  exact readMux1_hasInpLt M T n1 b _ hb1
    (fun r1 => readMux2_hasInpLt M T n1 n2 b (fun r2 => f r1 r2) hb2 (fun r2 => hf r1 r2))

theorem transMux2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (mk : (q : Fin M.Q) → Option Bool → Option Bool → Bool → PPTapeCircuit.Expr)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b)
    (hmk : ∀ q r1 r2 w, HasInpLt (mk q r1 r2 w) b) :
    HasInpLt (transMux2 M T n1 n2 mk) b := by
  unfold transMux2
  apply selExpr_hasInpLt
  · intro i hi; exact stateBit2_hasInpLt M T b i
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]
      apply readPairMux_hasInpLt M T n1 n2 b _ hb1 hb2
      intro r1 r2
      apply cellMux2_hasInpLt M T b
      intro w; exact hmk ⟨i, hq⟩ r1 r2 w
    · rw [dif_neg hq]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem transMux2_cf_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b)
    (mk : (q : Fin M.Q) → Option Bool → Option Bool → Bool → PPTapeCircuit.Expr)
    (hmk : ∀ q r1 r2 w i, (mk q r1 r2 w).HasInp i → False) :
    HasInpLt (transMux2 M T n1 n2 mk) b := by
  apply transMux2_hasInpLt M T n1 n2 b mk hb1 hb2
  intro q r1 r2 w i hi; exact absurd hi (hmk q r1 r2 w i)

theorem nextState2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat) (q' : Fin M.Q)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (nextStateExpr2 M T n1 n2 q') b := by
  unfold nextStateExpr2
  exact transMux2_cf_hasInpLt M T n1 n2 b hb1 hb2 _
    (fun q r1 r2 w i hi => by simp [PPTapeCircuit.Expr.HasInp] at hi)

theorem write2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (writeExpr2 M T n1 n2) b := by
  unfold writeExpr2
  exact transMux2_cf_hasInpLt M T n1 n2 b hb1 hb2 _
    (fun q r1 r2 w i hi => by simp [PPTapeCircuit.Expr.HasInp] at hi)

theorem workDir2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat) (d : Dir)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (workDirExpr2 M T n1 n2 d) b := by
  unfold workDirExpr2
  exact transMux2_cf_hasInpLt M T n1 n2 b hb1 hb2 _
    (fun q r1 r2 w i hi => by simp [PPTapeCircuit.Expr.HasInp] at hi)

theorem inputDir1_hasInpLt (M : Machine 2) (T n1 n2 b : Nat) (d : Dir)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (inputDir1Expr M T n1 n2 d) b := by
  unfold inputDir1Expr
  exact transMux2_cf_hasInpLt M T n1 n2 b hb1 hb2 _
    (fun q r1 r2 w i hi => by simp [PPTapeCircuit.Expr.HasInp] at hi)

theorem inputDir2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat) (d : Dir)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (inputDir2Expr M T n1 n2 d) b := by
  unfold inputDir2Expr
  exact transMux2_cf_hasInpLt M T n1 n2 b hb1 hb2 _
    (fun q r1 r2 w i hi => by simp [PPTapeCircuit.Expr.HasInp] at hi)

theorem nextCell2_hasInpLt (M : Machine 2) (T n1 n2 b p : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (nextCellExpr2 M T n1 n2 p) b := by
  unfold nextCellExpr2
  exact muxE_hasInpLt (wheadBit2_hasInpLt M T b p) (write2_hasInpLt M T n1 n2 b hb1 hb2)
    (cellBit2_hasInpLt M T b p)

theorem nextWHead2_hasInpLt (M : Machine 2) (T n1 n2 b p' : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (nextWHeadExpr2 M T n1 n2 p') b := by
  unfold nextWHeadExpr2
  apply selExpr_hasInpLt
  · intro i hi; exact wheadBit2_hasInpLt M T b i
  · intro i hi
    exact targetExpr_hasInpLt (workDirExpr2 M T n1 n2) p' i b
      (fun d => workDir2_hasInpLt M T n1 n2 b d hb1 hb2)

theorem nextInHead1_hasInpLt (M : Machine 2) (T n1 n2 b p' : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (nextInHead1Expr M T n1 n2 p') b := by
  unfold nextInHead1Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit1_hasInpLt M T b i
  · intro i hi
    exact targetExpr_hasInpLt (inputDir1Expr M T n1 n2) p' i b
      (fun d => inputDir1_hasInpLt M T n1 n2 b d hb1 hb2)

theorem nextInHead2_hasInpLt (M : Machine 2) (T n1 n2 b p' : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    HasInpLt (nextInHead2Expr M T n1 n2 p') b := by
  unfold nextInHead2Expr
  apply selExpr_hasInpLt
  · intro i hi; exact inBit2_hasInpLt M T b i
  · intro i hi
    exact targetExpr_hasInpLt (inputDir2Expr M T n1 n2) p' i b
      (fun d => inputDir2_hasInpLt M T n1 n2 b d hb1 hb2)

theorem stepAt2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) (j : Nat) :
    HasInpLt (stepAt2Expr M T n1 n2 j) b := by
  unfold stepAt2Expr
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]; exact nextState2_hasInpLt M T n1 n2 b ⟨j, h1⟩ hb1 hb2
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]; exact nextInHead1_hasInpLt M T n1 n2 b (j - M.Q) hb1 hb2
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (T + 1)
      · rw [if_pos h3]
        exact nextInHead2_hasInpLt M T n1 n2 b (j - (M.Q + (T + 1))) hb1 hb2
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1)
        · rw [if_pos h4]
          exact nextCell2_hasInpLt M T n1 n2 b
            (j - (M.Q + (T + 1) + (T + 1))) hb1 hb2
        · rw [if_neg h4]
          by_cases h5 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1)
          · rw [if_pos h5]
            exact nextWHead2_hasInpLt M T n1 n2 b
              (j - (M.Q + (T + 1) + (T + 1) + (2 * T + 1))) hb1 hb2
          · rw [if_neg h5]
            intro i hi; simp [PPTapeCircuit.Expr.HasInp] at hi

theorem stepVec2_hasInpLt (M : Machine 2) (T n1 n2 b : Nat)
    (hb1 : n1 ≤ b) (hb2 : n1 + n2 ≤ b) :
    ∀ e ∈ stepVec2Expr M T n1 n2, HasInpLt e b := by
  intro e he
  unfold stepVec2Expr at he
  rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
  exact stepAt2_hasInpLt M T n1 n2 b hb1 hb2 j

/-! ## Stage 2(d): layered build and the whole netlist

`emitAll` and all its correctness/well-formedness/input-bound/size lemmas are
already generic over the expression list, so they are reused verbatim.  Only
`buildLayers2` (which picks `stepVec2Expr`) and the layer invariant are new. -/

theorem stepVec2Expr_length (M : Machine 2) (T n1 n2 : Nat) :
    (stepVec2Expr M T n1 n2).length = regCount2 M.Q T := by
  simp [stepVec2Expr]

theorem enc2_length (M : Machine 2) (T : Nat) (A : AbsCfg2 M) :
    (enc2 T A).length = regCount2 M.Q T := by
  simp [enc2]

theorem stepVec2_get (M : Machine 2) (T n1 n2 : Nat) (j : Nat)
    (hj : j < regCount2 M.Q T) :
    (stepVec2Expr M T n1 n2)[j]? = some (stepAt2Expr M T n1 n2 j) := by
  unfold stepVec2Expr
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

theorem absStep2_x1 {M : Machine 2} (A : AbsCfg2 M) : (absStep2 A).x1 = A.x1 := rfl
theorem absStep2_x2 {M : Machine 2} (A : AbsCfg2 M) : (absStep2 A).x2 = A.x2 := rfl

def buildLayers2 (M : Machine 2) (T n1 n2 : Nat) :
    Nat → Nat → List Nat → List Gate × List Nat
  | 0, _, env => ([], env)
  | fuel + 1, k, env =>
      let re := emitAll (stepVec2Expr M T n1 n2) env k
      let rr := buildLayers2 M T n1 n2 fuel (k + re.1.length) re.2
      (re.1 ++ rr.1, rr.2)

theorem buildLayers2_correct (M : Machine 2) (T n1 n2 : Nat) (σ : Nat → Bool)
    (x w : BinStr)
    (hσ1 : ∀ i, i < n1 → σ i = x.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = w.getD i false)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length)
    (fuel k : Nat) (env : List Nat) (gatesSoFar : List Gate) (A : AbsCfg2 M)
    (hAx1 : A.x1 = x) (hAx2 : A.x2 = w) (hlen : gatesSoFar.length = k)
    (henvlen : env.length = regCount2 M.Q T)
    (henvok : ∀ j, j < regCount2 M.Q T → ∃ r, env[j]? = some r ∧ r < k)
    (hval : ∀ j, j < regCount2 M.Q T →
        (Netlist.evalListAux gatesSoFar [] σ).getD (env.getD j 0) false
          = (enc2 T A).getD j false)
    (hfuel : fuel ≤ T)
    (hip1 : A.ipos1 ≤ T - fuel) (hip2 : A.ipos2 ≤ T - fuel)
    (hwh : A.wh ≤ 2 * T - fuel) :
    ∀ j, j < regCount2 M.Q T →
      ∃ r, (buildLayers2 M T n1 n2 fuel k env).2[j]? = some r ∧
        r < k + (buildLayers2 M T n1 n2 fuel k env).1.length ∧
        (Netlist.evalListAux (gatesSoFar ++ (buildLayers2 M T n1 n2 fuel k env).1) [] σ).getD r false
          = (enc2 T (absRun2 fuel A)).getD j false := by
  induction fuel generalizing k env gatesSoFar A with
  | zero =>
      intro j hj
      have hR : regCount2 M.Q T = env.length := by rw [henvlen]
      have hjenv : j < env.length := by rw [← hR]; exact hj
      refine ⟨env[j], ?_, ?_, ?_⟩
      · show env[j]? = some env[j]
        exact List.getElem?_eq_getElem hjenv
      · obtain ⟨r0, hr0, hk0⟩ := henvok j hj
        rw [List.getElem?_eq_getElem hjenv] at hr0
        injection hr0 with heq
        rw [heq]; exact hk0
      · rw [show buildLayers2 M T n1 n2 0 k env = ([], env) from rfl, List.append_nil]
        have hgd : env.getD j 0 = env[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjenv]; rfl
        rw [← hgd]
        exact hval j hj
  | succ fuel ih =>
      intro j hj
      let re := emitAll (stepVec2Expr M T n1 n2) env k
      let kL := k + re.1.length
      let rr := buildLayers2 M T n1 n2 fuel kL re.2
      have hre : emitAll (stepVec2Expr M T n1 n2) env k = re := rfl
      have hrr : buildLayers2 M T n1 n2 fuel kL re.2 = rr := rfl
      have hR : regCount2 M.Q T = re.2.length := by
        rw [← hre, emitAll_length, stepVec2Expr_length]
      have hrelen : re.2.length = regCount2 M.Q T := by rw [hR]
      have hjL : j < re.2.length := by rw [hrelen]; exact hj
      have hout : re.2[j]? = some re.2[j] := List.getElem?_eq_getElem hjL
      have hlenV : (Netlist.evalListAux gatesSoFar [] σ).length = k := by
        simp [Netlist.evalListAux_length, hlen]
      obtain ⟨e, he, _hbound, hvalE⟩ :=
        emitAll_correct (stepVec2Expr M T n1 n2) env k (Netlist.evalListAux gatesSoFar [] σ) σ
          (stepVec2_subEnv M T n1 n2 env k henvok) hlenV j re.2[j] hout
      have hget := stepVec2_get M T n1 n2 j hj
      have heEq : e = stepAt2Expr M T n1 n2 j := by
        rw [hget] at he; injection he with hh; exact hh.symm
      have hregs : (stepAt2Expr M T n1 n2 j).RegsBelow (regCount2 M.Q T) :=
        stepAt2_regsBelow M T n1 n2 j hj
      have hcons : ∀ i, i < (enc2 T A).length →
          (Netlist.evalListAux gatesSoFar [] σ).getD (env.getD i 0) false
            = (enc2 T A).getD i false := by
        intro i hi; rw [enc2_length] at hi; exact hval i hi
      have hstepv : ∀ i, i < regCount2 M.Q T →
          (stepAt2Expr M T n1 n2 i).evalV σ (enc2 T A)
            = (enc2 T (absStep2 A)).getD i false := by
        intro i hi
        rw [stepAt2_eval M T n1 n2 A σ
              (fun jj hjj => by rw [hAx1]; exact hσ1 jj hjj)
              (fun jj hjj => by rw [hAx2]; exact hσ2 jj hjj)
              (by rw [hAx1]; exact hn1) (by rw [hAx2]; exact hn2)
              (by omega) (by omega) (by omega) i hi]
        exact (enc2_getD T (absStep2 A) i hi).symm
      have hvalL : ∀ i, i < regCount2 M.Q T →
          (Netlist.evalListAux (gatesSoFar ++ re.1) [] σ).getD (re.2.getD i 0) false
            = (enc2 T (absStep2 A)).getD i false := by
        intro i hi
        have hiL : i < re.2.length := by rw [hrelen]; exact hi
        have houti : re.2[i]? = some re.2[i] := List.getElem?_eq_getElem hiL
        obtain ⟨e', he', _hb', hv'⟩ :=
          emitAll_correct (stepVec2Expr M T n1 n2) env k
            (Netlist.evalListAux gatesSoFar [] σ) σ
            (stepVec2_subEnv M T n1 n2 env k henvok) hlenV i re.2[i] houti
        have hget' := stepVec2_get M T n1 n2 i hi
        have he'eq : e' = stepAt2Expr M T n1 n2 i := by
          rw [hget'] at he'; injection he' with hh; exact hh.symm
        rw [Netlist.evalListAux_append]
        have hgdi : re.2.getD i 0 = re.2[i] := by
          rw [List.getD_eq_getElem?_getD, houti]; rfl
        rw [hgdi, hv', he'eq]
        rw [evalEnv_eq_evalV (e := stepAt2Expr M T n1 n2 i) (v := enc2 T A)
              (enc2_length M T A ▸ stepAt2_regsBelow M T n1 n2 i hi)
              (by intro ii hii; rw [enc2_length] at hii; exact hval ii hii)]
        exact hstepv i hi
      have hlenL : (gatesSoFar ++ re.1).length = kL := by
        rw [List.length_append, hlen]
      have henvokL : ∀ i, i < regCount2 M.Q T →
          ∃ r, re.2[i]? = some r ∧ r < kL := by
        intro i hi
        have hiL : i < re.2.length := by rw [hrelen]; exact hi
        obtain ⟨e', he', hb', _hv'⟩ :=
          emitAll_correct (stepVec2Expr M T n1 n2) env k
            (Netlist.evalListAux gatesSoFar [] σ) σ
            (stepVec2_subEnv M T n1 n2 env k henvok) hlenV i re.2[i]
            (List.getElem?_eq_getElem hiL)
        exact ⟨re.2[i], List.getElem?_eq_getElem hiL, hb'⟩
      have hfuel' : fuel ≤ T := by omega
      have hip1' : (absStep2 A).ipos1 ≤ T - fuel := by
        have := hip1
        have hstep : (absStep2 A).ipos1
            = shiftHead A.ipos1
                ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
                  (absCell2 A)).2.2.2 0) := absStep2_ipos1_r A
        rw [hstep]
        cases ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.2 0) <;> simp [shiftHead] <;> omega
      have hip2' : (absStep2 A).ipos2 ≤ T - fuel := by
        have := hip2
        have hstep : (absStep2 A).ipos2
            = shiftHead A.ipos2
                ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
                  (absCell2 A)).2.2.2 1) := absStep2_ipos2_r A
        rw [hstep]
        cases ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.2 1) <;> simp [shiftHead] <;> omega
      have hwh' : (absStep2 A).wh ≤ 2 * T - fuel := by
        have := hwh
        have hstep : (absStep2 A).wh
            = shiftHead A.wh
                ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
                  (absCell2 A)).2.2.1) := absStep2_wh_r A
        rw [hstep]
        cases ((M.step A.st (fun i => if i = 0 then absRead1 A else absRead2 A)
          (absCell2 A)).2.2.1) <;> simp [shiftHead] <;> omega
      have hAx1' : (absStep2 A).x1 = x := by rw [absStep2_x1, hAx1]
      have hAx2' : (absStep2 A).x2 = w := by rw [absStep2_x2, hAx2]
      obtain ⟨r, hrout, hrbound, hrval⟩ :=
        ih kL re.2 (gatesSoFar ++ re.1) (absStep2 A) hAx1' hAx2' hlenL hrelen
          henvokL hvalL hfuel' hip1' hip2' hwh' j hj
      have hbuild : buildLayers2 M T n1 n2 (fuel + 1) k env = (re.1 ++ rr.1, rr.2) := rfl
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [hbuild]; exact hrout
      · rw [hbuild, List.length_append]
        have he : k + (re.1.length + rr.1.length) = kL + rr.1.length := by
          rw [show kL = k + re.1.length from rfl]; omega
        rw [he]; exact hrbound
      · rw [hbuild]
        rw [show gatesSoFar ++ (re.1 ++ rr.1) = (gatesSoFar ++ re.1) ++ rr.1 from
          (List.append_assoc _ _ _).symm]
        rw [show absRun2 (fuel + 1) A = absRun2 fuel (absStep2 A) from rfl]
        exact hrval

theorem enc2At_startAbs2_irrel (M : Machine 2) (T j : Nat) (x w : BinStr) :
    enc2At T (startAbs2 M [] [] T) j = enc2At T (startAbs2 M x w T) j := rfl

def initGates2 (M : Machine 2) (T : Nat) : List Gate :=
  (List.range (regCount2 M.Q T)).map (fun j => Gate.const (enc2At T (startAbs2 M [] [] T) j))

def initOuts2 (M : Machine 2) (T : Nat) : List Nat := List.range (regCount2 M.Q T)

theorem initGates2_length (M : Machine 2) (T : Nat) :
    (initGates2 M T).length = regCount2 M.Q T := by
  simp [initGates2]

theorem initOuts2_length (M : Machine 2) (T : Nat) :
    (initOuts2 M T).length = regCount2 M.Q T := by
  simp [initOuts2]

theorem init_eval2 (M : Machine 2) (T : Nat) (x w : BinStr) (σ : Nat → Bool) :
    Netlist.evalList (initGates2 M T) σ = enc2 T (startAbs2 M x w T) := by
  unfold initGates2 enc2
  rw [show (List.range (regCount2 M.Q T)).map
        (fun j => Gate.const (enc2At T (startAbs2 M [] [] T) j))
      = List.map Gate.const
          ((List.range (regCount2 M.Q T)).map (enc2At T (startAbs2 M [] [] T)))
      from (List.map_map (g := Gate.const)
              (f := fun j => enc2At T (startAbs2 M [] [] T) j)
              (l := List.range (regCount2 M.Q T))).symm]
  rw [evalList_consts]
  apply List.map_congr_left
  intro j hj
  exact enc2At_startAbs2_irrel M T j x w

def buildAll2 (M : Machine 2) (T n1 n2 : Nat) : List Gate × List Nat :=
  buildLayers2 M T n1 n2 T (regCount2 M.Q T) (initOuts2 M T)

def acceptExpr2 (M : Machine 2) (T : Nat) : PPTapeCircuit.Expr :=
  selExpr M.Q (stateBit2 M)
    (fun q => if hq : q < M.Q then PPTapeCircuit.Expr.cf (M.accept ⟨q, hq⟩)
              else PPTapeCircuit.Expr.cf false)

def acceptGates2 (M : Machine 2) (T n1 n2 : Nat) : List Gate :=
  emitEnv (acceptExpr2 M T) (buildAll2 M T n1 n2).2
    (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) |>.1

def tapeNetlist2 (M : Machine 2) (T n1 n2 : Nat) : Netlist :=
  ⟨initGates2 M T ++ (buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2⟩

theorem buildAll2_hyp_init (M : Machine 2) (T n1 n2 : Nat) (x w : BinStr)
    (σ : Nat → Bool) (hσ1 : ∀ i, i < n1 → σ i = x.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = w.getD i false)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length) :
    ∀ j, j < regCount2 M.Q T →
      ∃ r, (initOuts2 M T)[j]? = some r ∧ r < regCount2 M.Q T := by
  intro j hj
  refine ⟨j, ?_, hj⟩
  unfold initOuts2
  exact List.getElem?_range hj

theorem buildAll2_hyp_val (M : Machine 2) (T n1 n2 : Nat) (x w : BinStr)
    (σ : Nat → Bool) (hσ1 : ∀ i, i < n1 → σ i = x.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = w.getD i false)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length) :
    ∀ j, j < regCount2 M.Q T →
      (Netlist.evalListAux (initGates2 M T) [] σ).getD ((initOuts2 M T).getD j 0) false
        = (enc2 T (startAbs2 M x w T)).getD j false := by
  intro j hj
  have hgd : (initOuts2 M T).getD j 0 = j := by
    unfold initOuts2
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
  rw [hgd]
  show (Netlist.evalListAux (initGates2 M T) [] σ).getD j false
      = (enc2 T (startAbs2 M x w T)).getD j false
  have hv : Netlist.evalListAux (initGates2 M T) [] σ = enc2 T (startAbs2 M x w T) :=
    init_eval2 M T x w σ
  rw [hv]

theorem buildAll2_correct (M : Machine 2) (T n1 n2 : Nat) (x w : BinStr)
    (σ : Nat → Bool) (hσ1 : ∀ i, i < n1 → σ i = x.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = w.getD i false)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length) :
    ∀ j, j < regCount2 M.Q T →
      ∃ r, (buildAll2 M T n1 n2).2[j]? = some r ∧
        r < regCount2 M.Q T + (buildAll2 M T n1 n2).1.length ∧
        (Netlist.evalListAux (initGates2 M T ++ (buildAll2 M T n1 n2).1) [] σ).getD r false
          = (enc2 T (absRun2 T (startAbs2 M x w T))).getD j false := by
  unfold buildAll2
  apply buildLayers2_correct M T n1 n2 σ x w hσ1 hσ2 hn1 hn2 T
    (regCount2 M.Q T) (initOuts2 M T) (initGates2 M T) (startAbs2 M x w T)
  · rfl
  · rfl
  · exact initGates2_length M T
  · exact initOuts2_length M T
  · exact buildAll2_hyp_init M T n1 n2 x w σ hσ1 hσ2 hn1 hn2
  · exact buildAll2_hyp_val M T n1 n2 x w σ hσ1 hσ2 hn1 hn2
  · exact Nat.le_refl T
  · show (startAbs2 M x w T).ipos1 ≤ T - T
    simp only [startAbs2]; omega
  · show (startAbs2 M x w T).ipos2 ≤ T - T
    simp only [startAbs2]; omega
  · show (startAbs2 M x w T).wh ≤ 2 * T - T
    simp only [startAbs2]; omega

theorem acceptExpr2_regsBelow (M : Machine 2) (T : Nat) :
    (acceptExpr2 M T).RegsBelow (regCount2 M.Q T) := by
  unfold acceptExpr2
  apply selExpr_regsBelow
  · intro i hi; exact stateBit2_regsBelow M T i hi
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]; trivial
    · rw [dif_neg hq]; trivial

theorem acceptExpr2_eval (M : Machine 2) (T n1 n2 : Nat) (x w : BinStr)
    (σ : Nat → Bool) (hσ1 : ∀ i, i < n1 → σ i = x.getD i false)
    (hσ2 : ∀ i, i < n2 → σ (n1 + i) = w.getD i false)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length) :
    (acceptExpr2 M T).evalEnv σ
        (Netlist.evalListAux (initGates2 M T ++ (buildAll2 M T n1 n2).1) [] σ)
        (buildAll2 M T n1 n2).2
      = M.accept (absRun2 T (startAbs2 M x w T)).st := by
  rw [evalEnv_eq_evalV (e := acceptExpr2 M T)
        (v := enc2 T (absRun2 T (startAbs2 M x w T)))
        (enc2_length M T (absRun2 T (startAbs2 M x w T)) ▸ acceptExpr2_regsBelow M T) ?_]
  · unfold acceptExpr2
    have hb : ∀ i, i < M.Q →
        (stateBit2 M i).evalV σ (enc2 T (absRun2 T (startAbs2 M x w T)))
          = decide (i = (absRun2 T (startAbs2 M x w T)).st.val) := by
      intro i hi
      rw [enc2_stateBit M T (absRun2 T (startAbs2 M x w T)) σ i hi]
    rw [selExpr_eval M.Q (stateBit2 M) _ σ (enc2 T (absRun2 T (startAbs2 M x w T)))
          (absRun2 T (startAbs2 M x w T)).st.val
          (absRun2 T (startAbs2 M x w T)).st.isLt hb]
    rw [dif_pos (absRun2 T (startAbs2 M x w T)).st.isLt]
    rfl
  · intro j hj
    rw [enc2_length] at hj
    obtain ⟨r, hout, _hbound, hvalr⟩ :=
      buildAll2_correct M T n1 n2 x w σ hσ1 hσ2 hn1 hn2 j hj
    have hgd : (buildAll2 M T n1 n2).2.getD j 0 = r := by
      rw [List.getD_eq_getElem?_getD, hout]; rfl
    rw [hgd]
    exact hvalr

theorem tapeNetlist2_eval (M : Machine 2) (T n1 n2 : Nat) (x w : BinStr)
    (hn1 : n1 = x.length) (hn2 : n2 = w.length) :
    (tapeNetlist2 M T n1 n2).eval (bitOf (x ++ w))
      = M.accept (absRun2 T (startAbs2 M x w T)).st := by
  have hQ : 0 < M.Q := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  have hσ1 : ∀ i, i < n1 → bitOf (x ++ w) i = x.getD i false := by
    intro i hi
    rw [bitOf_eq_getD]
    have hi' : i < x.length := by rw [← hn1]; exact hi
    rw [PVNP.getD_append_left hi']
  have hσ2 : ∀ i, i < n2 → bitOf (x ++ w) (n1 + i) = w.getD i false := by
    intro i hi
    rw [bitOf_eq_getD]
    have hi' : i < w.length := by rw [← hn2]; exact hi
    rw [hn1, PVNP.getD_append_right]
  have hlenV : (Netlist.evalListAux
        (initGates2 M T ++ (buildAll2 M T n1 n2).1) [] (bitOf (x ++ w))).length
      = regCount2 M.Q T + (buildAll2 M T n1 n2).1.length := by
    rw [Netlist.evalListAux_length]
    simp [initGates2_length]
  have hsub : (acceptExpr2 M T).SubEnv (buildAll2 M T n1 n2).2
      (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) := by
    refine regsBelow_subEnv (acceptExpr2_regsBelow M T) ?_
    intro j hj
    obtain ⟨r, hr, hb, _⟩ :=
      buildAll2_correct M T n1 n2 x w (bitOf (x ++ w)) hσ1 hσ2 hn1 hn2 j hj
    exact ⟨r, hr, hb⟩
  have hroot : (emitEnv (acceptExpr2 M T) (buildAll2 M T n1 n2).2
        (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)).2 + 1
      = (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)
        + (emitEnv (acceptExpr2 M T) (buildAll2 M T n1 n2).2
            (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)).1.length := by
    unfold acceptExpr2
    exact selExpr_emitEnv_index M.Q (stateBit2 M) _ _ _ hQ
  have hidx : (initGates2 M T ++ ((buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2)).length - 1
      = (emitEnv (acceptExpr2 M T) (buildAll2 M T n1 n2).2
          (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)).2 := by
    unfold acceptGates2
    rw [List.length_append, List.length_append, initGates2_length]
    omega
  have hcomb : Netlist.evalListAux (buildAll2 M T n1 n2).1
        (Netlist.evalList (initGates2 M T) (bitOf (x ++ w))) (bitOf (x ++ w))
      = Netlist.evalListAux (initGates2 M T ++ (buildAll2 M T n1 n2).1)
          [] (bitOf (x ++ w)) := by
    rw [Netlist.evalListAux_append]
    rfl
  have haccval := emitEnv_eval (acceptExpr2 M T) (buildAll2 M T n1 n2).2
      (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)
      (Netlist.evalListAux (initGates2 M T ++ (buildAll2 M T n1 n2).1)
        [] (bitOf (x ++ w))) (bitOf (x ++ w))
      hsub hlenV
  unfold tapeNetlist2
  rw [Netlist.eval]
  rw [show initGates2 M T ++ (buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2
        = initGates2 M T ++ ((buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2) from
      (List.append_assoc _ _ _)]
  rw [Netlist.evalList_append]
  rw [Netlist.evalListAux_append]
  dsimp only []
  rw [hcomb, hidx]
  show (Netlist.evalListAux (acceptGates2 M T n1 n2)
      (Netlist.evalListAux (initGates2 M T ++ (buildAll2 M T n1 n2).1)
        [] (bitOf (x ++ w))) (bitOf (x ++ w))).getD
      (emitEnv (acceptExpr2 M T) (buildAll2 M T n1 n2).2
        (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)).2 false
    = M.accept (absRun2 T (startAbs2 M x w T)).st
  unfold acceptGates2
  rw [haccval]
  exact acceptExpr2_eval M T n1 n2 x w (bitOf (x ++ w)) hσ1 hσ2 hn1 hn2

/-! ### Padded-versus-blank equivalence for two input tapes -/

def CfgAgree2 {M : Machine 2} (c₁ c₂ : Config 2 M) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputs = c₂.inputs ∧ TapeAgree c₁.work c₂.work

theorem stepCfg2_cfgAgree {M : Machine 2} {c₁ c₂ : Config 2 M}
    (h : CfgAgree2 c₁ c₂) :
    CfgAgree2 (stepCfg M c₁) (stepCfg M c₂) := by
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

theorem padded_start_agree2 (M : Machine 2) (T : Nat) (args : Fin 2 → BinStr) :
    CfgAgree2 (paddedStart2 M T (args 0) (args 1)) (startCfg M args) := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    rcases fin2_eq_zero_or_one i with h | h <;> subst h <;>
      simp [paddedStart2, startCfg]
  · refine ⟨rfl, ?_, ?_⟩
    · intro i
      simp only [paddedStart2, startCfg, Tape.blank, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl
    · intro i
      simp only [paddedStart2, startCfg, Tape.blank, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl

theorem run_cfgAgree2 (M : Machine 2) (T : Nat) (args : Fin 2 → BinStr) :
    ∀ t, CfgAgree2 (run M t (paddedStart2 M T (args 0) (args 1)))
      (run M t (startCfg M args)) := by
  intro t
  induction t with
  | zero => exact padded_start_agree2 M T args
  | succ n ih =>
      rw [run, run]
      exact stepCfg2_cfgAgree ih

theorem run_padded_state_eq2 (M : Machine 2) (T : Nat) (args : Fin 2 → BinStr) :
    (run M T (paddedStart2 M T (args 0) (args 1))).state
      = (run M T (startCfg M args)).state :=
  (run_cfgAgree2 M T args T).1

theorem tapeNetlist2_eval_startCfg (M : Machine 2) (T n1 n2 : Nat)
    (args : Fin 2 → BinStr)
    (hn1 : n1 = (args 0).length) (hn2 : n2 = (args 1).length) :
    (tapeNetlist2 M T n1 n2).eval (bitOf ((args 0) ++ (args 1)))
      = M.accept (run M T (startCfg M args)).state := by
  rw [tapeNetlist2_eval M T n1 n2 (args 0) (args 1) hn1 hn2]
  have h1 : (absRun2 T (startAbs2 M (args 0) (args 1) T)).st
      = (run M T (paddedStart2 M T (args 0) (args 1))).state := by
    have h := congrArg (fun c : Config 2 M => c.state)
      (toConfig2_absRun (M := M) T (args 0) (args 1) T (Nat.le_refl T))
    exact h
  rw [h1, run_padded_state_eq2]

/-! ## Stage 3, item 1: layer weight and gate counts -/

def layerWeight2 (M : Machine 2) (T n1 n2 : Nat) : Nat :=
  sumNat ((stepVec2Expr M T n1 n2).map PPTapeCircuit.Expr.weight)

theorem initGates2_numGates (M : Machine 2) (T : Nat) :
    sumNat ((initGates2 M T).map Gate.numGates) = regCount2 M.Q T := by
  unfold initGates2
  have h : ∀ l : List Nat,
      sumNat ((l.map (fun j => Gate.const (enc2At T (startAbs2 M [] [] T) j))).map Gate.numGates)
        = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, Gate.numGates, sumNat]
        rw [ih]; simp only [List.length_cons]; omega
  simpa using h (List.range (regCount2 M.Q T))

theorem buildLayers2_numGates (M : Machine 2) (T n1 n2 : Nat) :
    ∀ (fuel k : Nat) (env : List Nat),
      sumNat ((buildLayers2 M T n1 n2 fuel k env).1.map Gate.numGates)
        = fuel * layerWeight2 M T n1 n2 := by
  intro fuel
  induction fuel with
  | zero => intro k env; simp [buildLayers2, sumNat]
  | succ fuel ih =>
      intro k env
      dsimp only [buildLayers2]
      rw [List.map_append, sumNat_append]
      rw [emitAll_numGates (stepVec2Expr M T n1 n2) env k]
      rw [ih (k + (emitAll (stepVec2Expr M T n1 n2) env k).1.length)
            (emitAll (stepVec2Expr M T n1 n2) env k).2]
      unfold layerWeight2
      rw [Nat.succ_mul, Nat.add_comm]

theorem buildAll2_numGates (M : Machine 2) (T n1 n2 : Nat) :
    sumNat ((buildAll2 M T n1 n2).1.map Gate.numGates)
      = T * layerWeight2 M T n1 n2 := by
  unfold buildAll2
  exact buildLayers2_numGates M T n1 n2 T (regCount2 M.Q T) (initOuts2 M T)

theorem acceptGates2_numGates (M : Machine 2) (T n1 n2 : Nat) :
    sumNat ((acceptGates2 M T n1 n2).map Gate.numGates) = (acceptExpr2 M T).weight := by
  unfold acceptGates2
  exact emitEnv_numGates (acceptExpr2 M T) (buildAll2 M T n1 n2).2
    (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)

theorem tapeNetlist2_numGates (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).numGates
      = regCount2 M.Q T + T * layerWeight2 M T n1 n2 + (acceptExpr2 M T).weight := by
  unfold tapeNetlist2 Netlist.numGates
  rw [show initGates2 M T ++ (buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2
        = initGates2 M T ++ ((buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2) from
      (List.append_assoc _ _ _)]
  rw [List.map_append, List.map_append, sumNat_append, sumNat_append]
  rw [initGates2_numGates M T, buildAll2_numGates M T n1 n2,
      acceptGates2_numGates M T n1 n2]
  omega

#print axioms initGates2_numGates
#print axioms buildLayers2_numGates
#print axioms buildAll2_numGates
#print axioms acceptGates2_numGates
#print axioms tapeNetlist2_numGates

#print axioms buildAll2_correct
#print axioms tapeNetlist2_eval
#print axioms tapeNetlist2_eval_startCfg
#print axioms tapeNetlist2_eval

#print axioms buildLayers2_correct

#print axioms stepAt2_hasInpLt
#print axioms stepVec2_hasInpLt

#print axioms stepAt2_regsBelow
#print axioms stepVec2_regsBelow
#print axioms stepVec2_subEnv

#print axioms nextState2_eval
#print axioms write2_eval
#print axioms workDir2_eval
#print axioms inputDir1_eval
#print axioms inputDir2_eval
#print axioms nextCell2_eval
#print axioms nextWHead2_eval
#print axioms nextInHead1_eval
#print axioms nextInHead2_eval
#print axioms stepAt2_eval

#print axioms eval_readNone1
#print axioms eval_readTrue1
#print axioms eval_readNone2
#print axioms eval_readTrue2
#print axioms eval_cellAtHead2
#print axioms readMux1_eval
#print axioms readMux2_eval
#print axioms readPairMux_eval
#print axioms cellMux2_eval
#print axioms transMux2_eval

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

/-! ## Stage 3, item 2: weight bounds for the new gadgets

All bounds use `K = M.Q + T + 2`, the same normalising atom as the one-tape
file.  `readTrue2` adds one `inp (off+p)` leaf (weight 1, unchanged), while
`transMux2` nests two reads, hence the larger constants. -/

theorem readNone1_weight_le (M : Machine 2) (T n : Nat) :
    (readNone1Expr M T n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readNone1Expr
  have h := selExpr_weight_le (T + 1) (inBit1 M T)
    (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p))) 0 1
    (fun i hi => by unfold inBit1; rw [weight_reg]; omega)
    (fun i hi => by rw [weight_cf]; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem readTrue1_weight_le (M : Machine 2) (T n : Nat) :
    (readTrue1Expr M T n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readTrue1Expr
  have hv : ∀ i, i < T + 1 →
      (if i < n then PPTapeCircuit.Expr.inp i else PPTapeCircuit.Expr.cf false).weight ≤ 1 := by
    intro i hi
    by_cases h : i < n
    · rw [if_pos h, weight_inp]; omega
    · rw [if_neg h, weight_cf]; omega
  have h := selExpr_weight_le (T + 1) (inBit1 M T)
    (fun p => if p < n then PPTapeCircuit.Expr.inp p else PPTapeCircuit.Expr.cf false) 0 1
    (fun i hi => by unfold inBit1; rw [weight_reg]; omega) hv
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem readNone2_weight_le (M : Machine 2) (T n : Nat) :
    (readNone2Expr M T n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readNone2Expr
  have h := selExpr_weight_le (T + 1) (inBit2 M T)
    (fun p => PPTapeCircuit.Expr.cf (decide (n ≤ p))) 0 1
    (fun i hi => by unfold inBit2; rw [weight_reg]; omega)
    (fun i hi => by rw [weight_cf]; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem readTrue2_weight_le (M : Machine 2) (T off n : Nat) :
    (readTrue2Expr M T off n).weight ≤ 6 * (M.Q + T + 2) := by
  unfold readTrue2Expr
  have hv : ∀ i, i < T + 1 →
      (if i < n then PPTapeCircuit.Expr.inp (off + i) else PPTapeCircuit.Expr.cf false).weight ≤ 1 := by
    intro i hi
    by_cases h : i < n
    · rw [if_pos h, weight_inp]; omega
    · rw [if_neg h, weight_cf]; omega
  have h := selExpr_weight_le (T + 1) (inBit2 M T)
    (fun p => if p < n then PPTapeCircuit.Expr.inp (off + p) else PPTapeCircuit.Expr.cf false) 0 1
    (fun i hi => by unfold inBit2; rw [weight_reg]; omega) hv
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem cellAtHead2_weight_le (M : Machine 2) (T : Nat) :
    (cellAtHead2Expr M T).weight ≤ 9 * (M.Q + T + 2) := by
  unfold cellAtHead2Expr
  have h := selExpr_weight_le (2 * T + 1) (wheadBit2 M T) (cellBit2 M T) 0 0
    (fun i hi => by unfold wheadBit2; rw [weight_reg]; omega)
    (fun i hi => by unfold cellBit2; rw [weight_reg]; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

theorem cellMux2_cf_weight_le (M : Machine 2) (T : Nat) (g : Bool → Bool) :
    (cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (g w))).weight ≤ 24 * (M.Q + T + 2) := by
  unfold cellMux2
  rw [weight_muxE]
  have hc := cellAtHead2_weight_le M T
  have hc' : 2 * (cellAtHead2Expr M T).weight ≤ 18 * (M.Q + T + 2) := by
    have := Nat.mul_le_mul_left 2 hc
    omega
  have h1 : (PPTapeCircuit.Expr.cf (g true)).weight ≤ 1 := by rw [weight_cf]; omega
  have h2 : (PPTapeCircuit.Expr.cf (g false)).weight ≤ 1 := by rw [weight_cf]; omega
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hsum : 2 * (cellAtHead2Expr M T).weight + (PPTapeCircuit.Expr.cf (g true)).weight
      + (PPTapeCircuit.Expr.cf (g false)).weight + 4
      ≤ 18 * (M.Q + T + 2) + 1 + 1 + 4 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc' h1) h2) (Nat.le_refl 4)
  have hval : 18 * (M.Q + T + 2) + 1 + 1 + 4 ≤ 24 * (M.Q + T + 2) := by omega
  exact Nat.le_trans hsum hval

theorem readMux1_weight_le (M : Machine 2) (T n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) (B : Nat)
    (hf : ∀ x, (f x).weight ≤ B) :
    (readMux1Expr M T n f).weight ≤ 24 * (M.Q + T + 2) + 3 * B + 8 := by
  unfold readMux1Expr
  rw [weight_muxE, weight_muxE]
  have hN := readNone1_weight_le M T n
  have hT := readTrue1_weight_le M T n
  have h0 := hf none
  have h1 := hf (some true)
  have h2 := hf (some false)
  omega

theorem readMux2_weight_le (M : Machine 2) (T off n : Nat)
    (f : Option Bool → PPTapeCircuit.Expr) (B : Nat)
    (hf : ∀ x, (f x).weight ≤ B) :
    (readMux2Expr M T off n f).weight ≤ 24 * (M.Q + T + 2) + 3 * B + 8 := by
  unfold readMux2Expr
  rw [weight_muxE, weight_muxE]
  have hN := readNone2_weight_le M T n
  have hT := readTrue2_weight_le M T off n
  have h0 := hf none
  have h1 := hf (some true)
  have h2 := hf (some false)
  omega

theorem readPairMux_cf_weight_le (M : Machine 2) (T n1 n2 : Nat)
    (b : Option Bool → Option Bool → Bool → Bool) :
    (readPairMux M T n1 n2
      (fun r1 r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b r1 r2 w)))).weight
      ≤ 344 * (M.Q + T + 2) := by
  unfold readPairMux
  dsimp only []
  have h2 : ∀ r1,
      (readMux2Expr M T n1 n2
        (fun r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b r1 r2 w)))).weight
        ≤ 96 * (M.Q + T + 2) + 8 := by
    intro r1
    have := readMux2_weight_le M T n1 n2
      (fun r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b r1 r2 w)))
      (24 * (M.Q + T + 2)) (fun r2 => cellMux2_cf_weight_le M T (fun w => b r1 r2 w))
    omega
  have := readMux1_weight_le M T n1
    (fun r1 => readMux2Expr M T n1 n2
      (fun r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b r1 r2 w))))
    (96 * (M.Q + T + 2) + 8) h2
  have hK : 1 ≤ M.Q + T + 2 := by omega
  omega

theorem transMux2_cf_weight_le (M : Machine 2) (T n1 n2 : Nat)
    (b : Fin M.Q → Option Bool → Option Bool → Bool → Bool) :
    (transMux2 M T n1 n2 (fun q r1 r2 w => PPTapeCircuit.Expr.cf (b q r1 r2 w))).weight
      ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold transMux2
  have hb : ∀ i, i < M.Q → (stateBit2 M i).weight ≤ 0 := by
    intro i hi; unfold stateBit2; rw [weight_reg]; omega
  have hv : ∀ i, i < M.Q →
      (if hq : i < M.Q then
        readPairMux M T n1 n2
          (fun r1 r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b ⟨i, hq⟩ r1 r2 w)))
       else PPTapeCircuit.Expr.cf false).weight ≤ 344 * (M.Q + T + 2) := by
    intro i hi
    rw [dif_pos hi]
    exact readPairMux_cf_weight_le M T n1 n2 (fun r1 r2 w => b ⟨i, hi⟩ r1 r2 w)
  have hsel := selExpr_weight_le M.Q (stateBit2 M)
    (fun q => if hq : q < M.Q then
        readPairMux M T n1 n2
          (fun r1 r2 => cellMux2 M T (fun w => PPTapeCircuit.Expr.cf (b ⟨q, hq⟩ r1 r2 w)))
      else PPTapeCircuit.Expr.cf false) 0 (344 * (M.Q + T + 2)) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  have hQK : M.Q ≤ M.Q + T + 2 := by omega
  have hmul : M.Q * (344 * (M.Q + T + 2) + 4)
      ≤ (M.Q + T + 2) * (348 * (M.Q + T + 2)) :=
    Nat.mul_le_mul hQK (by omega)
  have heq : (M.Q + T + 2) * (348 * (M.Q + T + 2))
      = 348 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    rw [Nat.mul_comm (M.Q + T + 2) (348 * (M.Q + T + 2)), Nat.mul_assoc]
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have hNX : M.Q * (344 * (M.Q + T + 2) + 4) ≤ 348 * X := by
    rw [← hX]; exact heq ▸ hmul
  have hXpos : 1 ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa using this
  have hselX : (transMux2 M T n1 n2
      (fun q r1 r2 w => PPTapeCircuit.Expr.cf (b q r1 r2 w))).weight
      ≤ 1 + M.Q * (344 * (M.Q + T + 2) + 4) := hsel
  have hfin : 1 + 348 * X ≤ 400 * X := by omega
  exact Nat.le_trans (Nat.le_trans hselX (Nat.add_le_add_left hNX 1)) hfin

theorem nextState2_weight_le (M : Machine 2) (T n1 n2 : Nat) (q' : Fin M.Q) :
    (nextStateExpr2 M T n1 n2 q').weight
      ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold nextStateExpr2
  exact transMux2_cf_weight_le M T n1 n2
    (fun q r1 r2 w => decide ((M.step q (fun i => if i = 0 then r1 else r2) w).1 = q'))

theorem write2_weight_le (M : Machine 2) (T n1 n2 : Nat) :
    (writeExpr2 M T n1 n2).weight ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold writeExpr2
  exact transMux2_cf_weight_le M T n1 n2
    (fun q r1 r2 w => (M.step q (fun i => if i = 0 then r1 else r2) w).2.1)

theorem workDir2_weight_le (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (workDirExpr2 M T n1 n2 d).weight ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold workDirExpr2
  exact transMux2_cf_weight_le M T n1 n2
    (fun q r1 r2 w => decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.1 = d))

theorem inputDir1_weight_le (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (inputDir1Expr M T n1 n2 d).weight ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold inputDir1Expr
  exact transMux2_cf_weight_le M T n1 n2
    (fun q r1 r2 w => decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.2 0 = d))

theorem inputDir2_weight_le (M : Machine 2) (T n1 n2 : Nat) (d : Dir) :
    (inputDir2Expr M T n1 n2 d).weight ≤ 400 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold inputDir2Expr
  exact transMux2_cf_weight_le M T n1 n2
    (fun q r1 r2 w => decide ((M.step q (fun i => if i = 0 then r1 else r2) w).2.2.2 1 = d))

theorem nextCell2_weight_le (M : Machine 2) (T n1 n2 p : Nat) :
    (nextCellExpr2 M T n1 n2 p).weight ≤ 404 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
  unfold nextCellExpr2
  rw [weight_muxE]
  have hw := write2_weight_le M T n1 n2
  have hb : (wheadBit2 M T p).weight ≤ 0 := by unfold wheadBit2; rw [weight_reg]; omega
  have hc : (cellBit2 M T p).weight ≤ 0 := by unfold cellBit2; rw [weight_reg]; omega
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  have hXpos : 1 ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa using this
  have hwX : (writeExpr2 M T n1 n2).weight ≤ 400 * X := by rw [← hX]; exact hw
  omega

theorem nextInHead1_weight_le (M : Machine 2) (T n1 n2 p' : Nat) :
    (nextInHead1Expr M T n1 n2 p').weight
      ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold nextInHead1Expr
  have hb : ∀ i, i < T + 1 → (inBit1 M T i).weight ≤ 0 := by
    intro i hi; unfold inBit1; rw [weight_reg]; omega
  have hv : ∀ i, i < T + 1 →
      (targetExpr (inputDir1Expr M T n1 n2) p' i).weight
        ≤ 1300 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    intro i hi
    have ht := targetExpr_weight_le (inputDir1Expr M T n1 n2) p' i
      (400 * ((M.Q + T + 2) * (M.Q + T + 2)))
      (fun d => inputDir1_weight_le M T n1 n2 d)
    generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
    have hXpos : 1 ≤ X := by
      rw [← hX]
      have h1 : 1 ≤ M.Q + T + 2 := by omega
      have := Nat.mul_le_mul h1 h1
      simpa using this
    omega
  have hsel := selExpr_weight_le (T + 1) (inBit1 M T)
    (fun i => targetExpr (inputDir1Expr M T n1 n2) p' i) 0
    (1300 * ((M.Q + T + 2) * (M.Q + T + 2))) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  have hT1 : T + 1 ≤ 3 * (M.Q + T + 2) := by omega
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  generalize hY : (M.Q + T + 2) * X = Y
  have hXpos : 1 ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa using this
  have hKpos : 1 ≤ M.Q + T + 2 := by omega
  have hYpos : 1 ≤ Y := by
    rw [← hY]
    exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  have hle : 1300 * X + 4 ≤ 1304 * X := by omega
  have hmul : (T + 1) * (1300 * X + 4) ≤ (3 * (M.Q + T + 2)) * (1304 * X) :=
    Nat.mul_le_mul hT1 hle
  have heq : (3 * (M.Q + T + 2)) * (1304 * X) = 3912 * Y := by
    rw [← hY]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hN : (T + 1) * (1300 * X + 4) ≤ 3912 * Y := heq ▸ hmul
  have hselY : (nextInHead1Expr M T n1 n2 p').weight ≤ 1 + (T + 1) * (1300 * X + 4) := by
    rw [← hX]; exact hsel
  have hfin : 1 + 3912 * Y ≤ 4000 * Y := by omega
  exact Nat.le_trans (Nat.le_trans hselY (Nat.add_le_add_left hN 1)) hfin

theorem nextInHead2_weight_le (M : Machine 2) (T n1 n2 p' : Nat) :
    (nextInHead2Expr M T n1 n2 p').weight
      ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold nextInHead2Expr
  have hb : ∀ i, i < T + 1 → (inBit2 M T i).weight ≤ 0 := by
    intro i hi; unfold inBit2; rw [weight_reg]; omega
  have hv : ∀ i, i < T + 1 →
      (targetExpr (inputDir2Expr M T n1 n2) p' i).weight
        ≤ 1300 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    intro i hi
    have ht := targetExpr_weight_le (inputDir2Expr M T n1 n2) p' i
      (400 * ((M.Q + T + 2) * (M.Q + T + 2)))
      (fun d => inputDir2_weight_le M T n1 n2 d)
    generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
    have hXpos : 1 ≤ X := by
      rw [← hX]
      have h1 : 1 ≤ M.Q + T + 2 := by omega
      have := Nat.mul_le_mul h1 h1
      simpa using this
    omega
  have hsel := selExpr_weight_le (T + 1) (inBit2 M T)
    (fun i => targetExpr (inputDir2Expr M T n1 n2) p' i) 0
    (1300 * ((M.Q + T + 2) * (M.Q + T + 2))) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  have hT1 : T + 1 ≤ 3 * (M.Q + T + 2) := by omega
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  generalize hY : (M.Q + T + 2) * X = Y
  have hXpos : 1 ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa using this
  have hKpos : 1 ≤ M.Q + T + 2 := by omega
  have hYpos : 1 ≤ Y := by
    rw [← hY]
    exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  have hle : 1300 * X + 4 ≤ 1304 * X := by omega
  have hmul : (T + 1) * (1300 * X + 4) ≤ (3 * (M.Q + T + 2)) * (1304 * X) :=
    Nat.mul_le_mul hT1 hle
  have heq : (3 * (M.Q + T + 2)) * (1304 * X) = 3912 * Y := by
    rw [← hY]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hN : (T + 1) * (1300 * X + 4) ≤ 3912 * Y := heq ▸ hmul
  have hselY : (nextInHead2Expr M T n1 n2 p').weight ≤ 1 + (T + 1) * (1300 * X + 4) := by
    rw [← hX]; exact hsel
  have hfin : 1 + 3912 * Y ≤ 4000 * Y := by omega
  exact Nat.le_trans (Nat.le_trans hselY (Nat.add_le_add_left hN 1)) hfin

theorem nextWHead2_weight_le (M : Machine 2) (T n1 n2 p' : Nat) :
    (nextWHeadExpr2 M T n1 n2 p').weight
      ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold nextWHeadExpr2
  have hb : ∀ i, i < 2 * T + 1 → (wheadBit2 M T i).weight ≤ 0 := by
    intro i hi; unfold wheadBit2; rw [weight_reg]; omega
  have hv : ∀ i, i < 2 * T + 1 →
      (targetExpr (workDirExpr2 M T n1 n2) p' i).weight
        ≤ 1300 * ((M.Q + T + 2) * (M.Q + T + 2)) := by
    intro i hi
    have ht := targetExpr_weight_le (workDirExpr2 M T n1 n2) p' i
      (400 * ((M.Q + T + 2) * (M.Q + T + 2)))
      (fun d => workDir2_weight_le M T n1 n2 d)
    generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
    have hXpos : 1 ≤ X := by
      rw [← hX]
      have h1 : 1 ≤ M.Q + T + 2 := by omega
      have := Nat.mul_le_mul h1 h1
      simpa using this
    omega
  have hsel := selExpr_weight_le (2 * T + 1) (wheadBit2 M T)
    (fun i => targetExpr (workDirExpr2 M T n1 n2) p' i) 0
    (1300 * ((M.Q + T + 2) * (M.Q + T + 2))) hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at hsel
  have hT1 : 2 * T + 1 ≤ 3 * (M.Q + T + 2) := by omega
  generalize hX : (M.Q + T + 2) * (M.Q + T + 2) = X
  generalize hY : (M.Q + T + 2) * X = Y
  have hXpos : 1 ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ M.Q + T + 2 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa using this
  have hKpos : 1 ≤ M.Q + T + 2 := by omega
  have hYpos : 1 ≤ Y := by
    rw [← hY]
    exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  have hle : 1300 * X + 4 ≤ 1304 * X := by omega
  have hmul : (2 * T + 1) * (1300 * X + 4) ≤ (3 * (M.Q + T + 2)) * (1304 * X) :=
    Nat.mul_le_mul hT1 hle
  have heq : (3 * (M.Q + T + 2)) * (1304 * X) = 3912 * Y := by
    rw [← hY]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hN : (2 * T + 1) * (1300 * X + 4) ≤ 3912 * Y := heq ▸ hmul
  have hselY : (nextWHeadExpr2 M T n1 n2 p').weight ≤ 1 + (2 * T + 1) * (1300 * X + 4) := by
    rw [← hX]; exact hsel
  have hfin : 1 + 3912 * Y ≤ 4000 * Y := by omega
  exact Nat.le_trans (Nat.le_trans hselY (Nat.add_le_add_left hN 1)) hfin

theorem stepAt2_weight_le (M : Machine 2) (T n1 n2 j : Nat) :
    (stepAt2Expr M T n1 n2 j).weight
      ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
  unfold stepAt2Expr
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hsq : ∀ (c : Nat), c ≤ 4000 → c * ((M.Q + T + 2) * (M.Q + T + 2))
      ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) := by
    intro c hc
    exact Nat.le_trans (Nat.mul_le_mul_right ((M.Q + T + 2) * (M.Q + T + 2)) hc)
      (Nat.mul_le_mul_left 4000 (kk_le_k3 (M.Q + T + 2) hK))
  by_cases h1 : j < M.Q
  · rw [dif_pos h1]
    exact Nat.le_trans (nextState2_weight_le M T n1 n2 ⟨j, h1⟩) (hsq 400 (by omega))
  · rw [dif_neg h1]
    by_cases h2 : j < M.Q + (T + 1)
    · rw [if_pos h2]
      exact nextInHead1_weight_le M T n1 n2 (j - M.Q)
    · rw [if_neg h2]
      by_cases h3 : j < M.Q + (T + 1) + (T + 1)
      · rw [if_pos h3]
        exact nextInHead2_weight_le M T n1 n2 (j - (M.Q + (T + 1)))
      · rw [if_neg h3]
        by_cases h4 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1)
        · rw [if_pos h4]
          exact Nat.le_trans (nextCell2_weight_le M T n1 n2 _) (hsq 404 (by omega))
        · rw [if_neg h4]
          by_cases h5 : j < M.Q + (T + 1) + (T + 1) + (2 * T + 1) + (2 * T + 1)
          · rw [if_pos h5]
            exact nextWHead2_weight_le M T n1 n2 _
          · rw [if_neg h5]
            show (PPTapeCircuit.Expr.cf false).weight
              ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))
            rw [weight_cf]
            have h3pos := one_le_k3 (M.Q + T + 2) hK
            have hbig : 1 ≤ 4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) :=
              Nat.le_trans h3pos (Nat.le_mul_of_pos_left _ (by omega : 0 < 4000))
            omega

theorem layerWeight2_le (M : Machine 2) (T n1 n2 : Nat) :
    layerWeight2 M T n1 n2
      ≤ 40000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
  unfold layerWeight2 stepVec2Expr
  rw [List.map_map]
  have h := sumNat_map_le (List.range (regCount2 M.Q T))
    (fun j => (stepAt2Expr M T n1 n2 j).weight)
    (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))
    (fun j hj => stepAt2_weight_le M T n1 n2 j)
  have hlen : (List.range (regCount2 M.Q T)).length = regCount2 M.Q T := by simp
  rw [hlen] at h
  have hR : regCount2 M.Q T ≤ 9 * (M.Q + T + 2) := by unfold regCount2; omega
  have hmul : regCount2 M.Q T
        * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))
      ≤ (9 * (M.Q + T + 2))
        * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) :=
    Nat.mul_le_mul_right _ hR
  generalize hK : M.Q + T + 2 = K
  generalize hX : K * (K * K) = X
  generalize hY : K * X = Y
  have hKpos : 1 ≤ K := by omega
  have hXpos : 1 ≤ X := by
    rw [← hX]; exact one_le_k3 K hKpos
  have hYpos : 1 ≤ Y := by
    rw [← hY]; exact Nat.le_trans hKpos (Nat.le_mul_of_pos_right _ (by omega))
  have heq : (9 * K) * (4000 * X) = 36000 * Y := by
    rw [← hY]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hmulX : regCount2 M.Q T * (4000 * X) ≤ (9 * K) * (4000 * X) := by
    rw [← hX]; rw [← hK]; exact hmul
  have hN : regCount2 M.Q T * (4000 * X) ≤ 36000 * Y := heq ▸ hmulX
  have hXh : sumNat ((List.range (regCount2 M.Q T)).map
        (fun j => (stepAt2Expr M T n1 n2 j).weight))
      ≤ regCount2 M.Q T * (4000 * X) := by
    rw [← hX]; rw [← hK]; exact h
  have hfin : 36000 * Y ≤ 40000 * Y := Nat.mul_le_mul_right Y (by omega)
  exact Nat.le_trans (Nat.le_trans hXh hN) hfin

theorem acceptExpr2_weight_le (M : Machine 2) (T : Nat) :
    (acceptExpr2 M T).weight ≤ 6 * (M.Q + T + 2) := by
  unfold acceptExpr2
  have hb : ∀ i, i < M.Q → (stateBit2 M i).weight ≤ 0 := by
    intro i hi; unfold stateBit2; rw [weight_reg]; omega
  have hv : ∀ i, i < M.Q →
      (if hq : i < M.Q then PPTapeCircuit.Expr.cf (M.accept ⟨i, hq⟩)
       else PPTapeCircuit.Expr.cf false).weight ≤ 1 := by
    intro i hi; rw [dif_pos hi, weight_cf]; omega
  have h := selExpr_weight_le M.Q (stateBit2 M)
    (fun q => if hq : q < M.Q then PPTapeCircuit.Expr.cf (M.accept ⟨q, hq⟩)
              else PPTapeCircuit.Expr.cf false) 0 1 hb hv
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega

/-! ## Stage 3, item 3: polynomial gate bound -/

theorem tapeNetlist2_numGates_le (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).numGates
      ≤ 3 * ((regCount2 M.Q T + T + (acceptExpr2 M T).weight + 1)
              * (layerWeight2 M T n1 n2 + 1) * (T + 1)) := by
  rw [tapeNetlist2_numGates M T n1 n2]
  exact size_bound_helper (regCount2 M.Q T) T (layerWeight2 M T n1 n2)
    ((acceptExpr2 M T).weight)

theorem tapeNetlist2_numGates_k6 (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).numGates
      ≤ 5000000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
          * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
  have hb := tapeNetlist2_numGates_le M T n1 n2
  have hK : 1 ≤ M.Q + T + 2 := by omega
  have hR : regCount2 M.Q T ≤ 9 * (M.Q + T + 2) := by unfold regCount2; omega
  have hT : T ≤ M.Q + T + 2 := by omega
  have hA := acceptExpr2_weight_le M T
  have hS : regCount2 M.Q T + T + (acceptExpr2 M T).weight + 1
      ≤ 17 * (M.Q + T + 2) := by omega
  have hL := layerWeight2_le M T n1 n2
  have hK4 : 1 ≤ ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
    have h2 : 0 < M.Q + T + 2 := by omega
    exact Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h2))
  have hL1 : layerWeight2 M T n1 n2 + 1
      ≤ 40001 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))) := by
    omega
  have hT1 : T + 1 ≤ 2 * (M.Q + T + 2) := by omega
  have hprod : (regCount2 M.Q T + T + (acceptExpr2 M T).weight + 1)
        * (layerWeight2 M T n1 n2 + 1) * (T + 1)
      ≤ (17 * (M.Q + T + 2)) * (40001 * ((M.Q + T + 2) * ((M.Q + T + 2)
            * ((M.Q + T + 2) * (M.Q + T + 2))))) * (2 * (M.Q + T + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hS hL1) hT1
  have hmono : (17 * (M.Q + T + 2)) * (40001 * ((M.Q + T + 2) * ((M.Q + T + 2)
        * ((M.Q + T + 2) * (M.Q + T + 2))))) * (2 * (M.Q + T + 2))
      = (17 * 40001 * 2) * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
          * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hfin : 3 * ((regCount2 M.Q T + T + (acceptExpr2 M T).weight + 1)
        * (layerWeight2 M T n1 n2 + 1) * (T + 1))
      ≤ 5000000 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
          * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
    have hm := Nat.mul_le_mul_left 3 hprod
    rw [hmono] at hm
    have heq : 3 * (1360034 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
          * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))))
        = 4080102 * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
          * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2)))))) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [heq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans hb hfin

theorem tapeNetlist2_numGates_poly (M : Machine 2) (c deg : Nat) :
    ∃ a d : Nat, ∀ n1 n2 : Nat,
      (tapeNetlist2 M (c * (n1 + n2 + 1) ^ deg) n1 n2).numGates
        ≤ a * (n1 + n2 + 1) ^ d := by
  refine ⟨5000000 * (27 * (M.Q + c + 2)) ^ 6, 6 * Nat.max deg 1,
    fun n1 n2 => ?_⟩
  have hb := tapeNetlist2_numGates_k6 M (c * (n1 + n2 + 1) ^ deg) n1 n2
  have hK6eq : ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))))))
      = (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6 := by
    rw [show (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6
          = (((((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2) from by
      simp [Nat.pow_succ]]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hK6eq] at hb
  have hdeg : deg ≤ Nat.max deg 1 := Nat.le_max_left _ _
  have hNpos : 0 < n1 + n2 + 1 := by omega
  have hN1 : 1 ≤ (n1 + n2 + 1) ^ Nat.max deg 1 := Nat.one_le_pow _ _ hNpos
  have hE : 1 ≤ 9 * (M.Q + c + 2) := by omega
  have h1 : M.Q ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have : M.Q ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : c * (n1 + n2 + 1) ^ deg
      ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have hp : (n1 + n2 + 1) ^ deg ≤ (n1 + n2 + 1) ^ Nat.max deg 1 :=
      Nat.pow_le_pow_right hNpos hdeg
    have hc : c ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.mul_le_mul hc hp
  have h3 : 2 ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have : 2 ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hKle : M.Q + c * (n1 + n2 + 1) ^ deg + 2
      ≤ ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) := by
    have : M.Q + c * (n1 + n2 + 1) ^ deg + 2
        ≤ 3 * (9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1) := by omega
    rw [show 3 * (9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1)
          = (27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1 from by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]] at this
    exact this
  have hpow : (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6
      ≤ ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) ^ 6 :=
    Nat.pow_le_pow_left hKle 6
  have hsplit : ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) ^ 6
      = (27 * (M.Q + c + 2)) ^ 6 * ((n1 + n2 + 1) ^ Nat.max deg 1) ^ 6 :=
    Nat.mul_pow _ _ 6
  have hnn : ((n1 + n2 + 1) ^ Nat.max deg 1) ^ 6
      = (n1 + n2 + 1) ^ (6 * Nat.max deg 1) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [hsplit, hnn] at hpow
  calc (tapeNetlist2 M (c * (n1 + n2 + 1) ^ deg) n1 n2).numGates
      ≤ 5000000 * (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6 := hb
    _ ≤ 5000000 * ((27 * (M.Q + c + 2)) ^ 6
          * (n1 + n2 + 1) ^ (6 * Nat.max deg 1)) :=
        Nat.mul_le_mul_left _ hpow
    _ = (5000000 * (27 * (M.Q + c + 2)) ^ 6) * (n1 + n2 + 1) ^ (6 * Nat.max deg 1) :=
        (Nat.mul_assoc _ _ _).symm

/-! ## Stage 4: well-formedness and input-boundedness -/

theorem buildLayers2_wellFormed (M : Machine 2) (T n1 n2 : Nat) :
    ∀ (fuel k : Nat) (env : List Nat),
      (∀ j, j < regCount2 M.Q T → ∃ r, env[j]? = some r ∧ r < k) →
      Netlist.WellFormedFrom k (buildLayers2 M T n1 n2 fuel k env).1 := by
  intro fuel
  induction fuel with
  | zero => intro k env henvok; trivial
  | succ fuel ih =>
      intro k env henvok
      dsimp only [buildLayers2]
      have hsub : ∀ e ∈ stepVec2Expr M T n1 n2, e.SubEnv env k :=
        stepVec2_subEnv M T n1 n2 env k henvok
      have hwf : Netlist.WellFormedFrom k (emitAll (stepVec2Expr M T n1 n2) env k).1 :=
        emitAll_wellFormed _ _ _ hsub
      have henvok' : ∀ j, j < regCount2 M.Q T →
          ∃ r, (emitAll (stepVec2Expr M T n1 n2) env k).2[j]? = some r
            ∧ r < k + (emitAll (stepVec2Expr M T n1 n2) env k).1.length := by
        intro j hj
        have hrelen : (emitAll (stepVec2Expr M T n1 n2) env k).2.length = regCount2 M.Q T := by
          rw [emitAll_length, stepVec2Expr_length]
        have houti : (emitAll (stepVec2Expr M T n1 n2) env k).2[j]?
            = some (emitAll (stepVec2Expr M T n1 n2) env k).2[j] :=
          List.getElem?_eq_getElem (by rw [hrelen]; exact hj)
        obtain ⟨e, he, hb, _⟩ := emitAll_correct (stepVec2Expr M T n1 n2) env k
          (List.replicate k false) (fun _ => false) hsub
          (by simp) j (emitAll (stepVec2Expr M T n1 n2) env k).2[j] houti
        exact ⟨_, houti, hb⟩
      rw [Netlist.wellFormedFrom_append]
      exact ⟨hwf, ih (k + (emitAll (stepVec2Expr M T n1 n2) env k).1.length)
        (emitAll (stepVec2Expr M T n1 n2) env k).2 henvok'⟩

theorem buildAll2_wellFormed (M : Machine 2) (T n1 n2 : Nat) :
    Netlist.WellFormedFrom (regCount2 M.Q T) (buildAll2 M T n1 n2).1 := by
  unfold buildAll2
  exact buildLayers2_wellFormed M T n1 n2 T (regCount2 M.Q T) (initOuts2 M T)
    (fun j hj => ⟨j, by unfold initOuts2; exact List.getElem?_range hj, hj⟩)

theorem buildAll2_envok (M : Machine 2) (T n1 n2 : Nat) :
    ∀ j, j < regCount2 M.Q T →
      ∃ r, (buildAll2 M T n1 n2).2[j]? = some r
        ∧ r < regCount2 M.Q T + (buildAll2 M T n1 n2).1.length := by
  intro j hj
  have hσ1 : ∀ i, i < n1 → (fun _ => false) i = (List.replicate n1 false).getD i false := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  have hσ2 : ∀ i, i < n2 → (fun _ => false) (n1 + i) = (List.replicate n2 false).getD i false := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  obtain ⟨r, hr, hb, _⟩ := buildAll2_correct M T n1 n2
    (List.replicate n1 false) (List.replicate n2 false) (fun _ => false) hσ1 hσ2
    (by simp) (by simp) j hj
  exact ⟨r, hr, hb⟩

theorem initGates2_wellFormed (M : Machine 2) (T : Nat) :
    Netlist.WellFormedFrom 0 (initGates2 M T) := by
  unfold initGates2
  rw [show (List.range (regCount2 M.Q T)).map
        (fun j => Gate.const (enc2At T (startAbs2 M [] [] T) j))
      = List.map Gate.const
          ((List.range (regCount2 M.Q T)).map (enc2At T (startAbs2 M [] [] T)))
      from (List.map_map (g := Gate.const)
              (f := fun j => enc2At T (startAbs2 M [] [] T) j)
              (l := List.range (regCount2 M.Q T))).symm]
  exact constGates_wellFormed _ _

theorem tapeNetlist2_wellFormed (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).WellFormed := by
  unfold tapeNetlist2 Netlist.WellFormed
  rw [show initGates2 M T ++ (buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2
        = initGates2 M T ++ ((buildAll2 M T n1 n2).1 ++ acceptGates2 M T n1 n2) from
      (List.append_assoc _ _ _)]
  rw [Netlist.wellFormedFrom_append]
  refine ⟨initGates2_wellFormed M T, ?_⟩
  rw [Netlist.wellFormedFrom_append]
  simp only [initGates2_length, Nat.zero_add]
  have hsub : (acceptExpr2 M T).SubEnv (buildAll2 M T n1 n2).2
      (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) :=
    regsBelow_subEnv (acceptExpr2_regsBelow M T) (buildAll2_envok M T n1 n2)
  refine ⟨buildAll2_wellFormed M T n1 n2, ?_⟩
  show Netlist.WellFormedFrom (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length)
    (acceptGates2 M T n1 n2)
  exact emitEnv_wellFormed (acceptExpr2 M T) (buildAll2 M T n1 n2).2
    (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) hsub

theorem initGates2_inputsBelow (M : Machine 2) (T b : Nat) :
    ∀ g ∈ (initGates2 M T), g.inputsBelow b := by
  intro g hg
  unfold initGates2 at hg
  rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
  exact trivial

theorem acceptExpr2_hasInpLt (M : Machine 2) (T b : Nat) : HasInpLt (acceptExpr2 M T) b := by
  unfold acceptExpr2
  apply selExpr_hasInpLt
  · intro i hi; exact stateBit2_hasInpLt M T b i
  · intro i hi
    by_cases hq : i < M.Q
    · rw [dif_pos hq]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj
    · rw [dif_neg hq]; intro j hj; simp [PPTapeCircuit.Expr.HasInp] at hj

theorem buildLayers2_inputsBelow (M : Machine 2) (T n1 n2 : Nat) :
    ∀ (fuel k : Nat) (env : List Nat) (b : Nat), n1 ≤ b → n1 + n2 ≤ b →
      ∀ g ∈ (buildLayers2 M T n1 n2 fuel k env).1, g.inputsBelow b := by
  intro fuel
  induction fuel with
  | zero => intro k env b hb1 hb2 g hg; simp [buildLayers2] at hg
  | succ fuel ih =>
      intro k env b hb1 hb2 g hg
      dsimp only [buildLayers2] at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact emitAll_inputsBelow (stepVec2Expr M T n1 n2) env k b
          (fun e he i hi => stepVec2_hasInpLt M T n1 n2 b hb1 hb2 e he i hi) g hg
      · exact ih (k + (emitAll (stepVec2Expr M T n1 n2) env k).1.length)
          (emitAll (stepVec2Expr M T n1 n2) env k).2 b hb1 hb2 g hg

theorem tapeNetlist2_inputsBelow (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).inputsBelow (n1 + n2 + 1) := by
  intro g hg
  unfold tapeNetlist2 at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact initGates2_inputsBelow M T (n1 + n2 + 1) g hg
    · exact buildLayers2_inputsBelow M T n1 n2 T (regCount2 M.Q T) (initOuts2 M T)
        (n1 + n2 + 1) (by omega) (by omega) g hg
  · unfold acceptGates2 at hg
    exact emitEnv_inputsBelow (acceptExpr2 M T) (buildAll2 M T n1 n2).2
      (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) (n1 + n2 + 1)
      (fun i hi => acceptExpr2_hasInpLt M T (n1 + n2 + 1) i hi) g hg

/-! ## Stage 4 capstone: two-input `PolyTime` to a netlist family -/

theorem polyTime2_to_PPoly (V : BinStr → BinStr → Bool) (h : PolyTime2 V) :
    ∃ a d : Nat, ∀ x w : BinStr, ∃ N : Netlist,
      N.WellFormed ∧ N.inputsBelow ((x.length + w.length) + 1) ∧
      N.numGates ≤ a * ((x.length + w.length) + 1) ^ d ∧
      N.eval (bitOf (x ++ w)) = V x w := by
  obtain ⟨M, deg, c, hAbs, hbound⟩ := h
  obtain ⟨a, d, hsize⟩ := tapeNetlist2_numGates_poly M c deg
  refine ⟨a, d, fun x w => ?_⟩
  let args : Fin 2 → BinStr := fun i => if i = 0 then x else w
  have hargs0 : args 0 = x := by simp [args]
  have hargs1 : args 1 = w := by simp [args]
  have hlen : (args 0).length + (args 1).length = x.length + w.length := by
    rw [hargs0, hargs1]
  obtain ⟨t, htle, hhalt, hacc⟩ := hbound args
  have htleT : t ≤ c * ((x.length + w.length) + 1) ^ deg := by
    have hh := htle
    dsimp only [] at hh
    rw [hlen] at hh
    simpa using hh
  have hTsplit : c * ((x.length + w.length) + 1) ^ deg
      = t + (c * ((x.length + w.length) + 1) ^ deg - t) :=
    (Nat.add_sub_of_le htleT).symm
  have haccT : M.accept (run M (c * ((x.length + w.length) + 1) ^ deg)
      (startCfg M args)).state = V x w := by
    rw [hTsplit]
    rw [Absorbing.accept_stable hAbs (startCfg M args) t hhalt
          (c * ((x.length + w.length) + 1) ^ deg - t)]
    simpa [hargs0, hargs1] using hacc
  refine ⟨tapeNetlist2 M (c * ((x.length + w.length) + 1) ^ deg) x.length w.length,
    tapeNetlist2_wellFormed M _ _ _,
    tapeNetlist2_inputsBelow M _ _ _, ?_, ?_⟩
  · have hsz := hsize x.length w.length
    simpa using hsz
  · have hev := tapeNetlist2_eval_startCfg M
        (c * ((x.length + w.length) + 1) ^ deg) x.length w.length args
        (by rw [hargs0]) (by rw [hargs1])
    rw [hargs0, hargs1] at hev
    rw [hev, haccT]

#print axioms buildLayers2_wellFormed
#print axioms tapeNetlist2_wellFormed
#print axioms buildLayers2_inputsBelow
#print axioms tapeNetlist2_inputsBelow
#print axioms polyTime2_to_PPoly

#print axioms tapeNetlist2_numGates_le
#print axioms tapeNetlist2_numGates_k6
#print axioms tapeNetlist2_numGates_poly

#print axioms readTrue2_weight_le
#print axioms transMux2_cf_weight_le
#print axioms nextInHead1_weight_le
#print axioms nextInHead2_weight_le
#print axioms stepAt2_weight_le
#print axioms layerWeight2_le
#print axioms acceptExpr2_weight_le

end PPTwoTape
end PVNP
