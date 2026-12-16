import Percolator.Verify.AbstractExactCoreSpecTradeNettedSteps
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `tradeNettedCore` (Issue #171, keystone)

`tradeNettedCore_run` steps the compiled netted trade ONCE and returns the run as the sequence of up
to three `tradeCore` sub-calls (`SubRun`), each with the exact contents of the stack-resident
sub-args struct at call time, with `cBoth`, `rem1 = qty - cBoth`, `cHo = hoQty` and
`rem2 = rem1 - cHo` as explicit functions of the close caps, and the stack room of every link.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeNetted
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3 AbstractPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs AbstractExactCoreSpecTradeNettedSteps

/-- The residual opening of `tradeNettedCore` (compiled join point). -/
def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()

/-- The hand-off stage of `tradeNettedCore` followed by the residual opening. -/
def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1

/-- The residual opening from `s` to `t`: a `mode = 0` sub-call of size `rem2` when positive. -/
def OpenPhase (d m pB pS sub : Ptr) (key : UInt64) (aw : UInt8) (px fc rem2 : UInt64) (s t : SvmState) : Prop :=
  (rem2 > 0 → SubRun d m pB pS sub ⟨key, 0, aw, rem2, px, fc⟩ s t) ∧
  (¬ rem2 > 0 → t = s)

/-- Hand-off quantity `cHo` from the remaining quantity and the two recomputed close caps. -/
def hoQty (rem1 remS remB : UInt64) : UInt64 :=
  if remS > 0 then minU rem1 remS else if remB > 0 then minU rem1 remB else 0

/-- The hand-off stage from `s` to `t`: when `rem1 > 0` both close caps are recomputed (`remS` at
    `s`, `remB` at `sRS`), then a `mode = 2` sub-call (`pS → pB`) if `remS > 0`, else a `mode = 3`
    sub-call (`pB → pS`) if `remB > 0`, of size `hoQty`, and the residual opening of
    `rem2 = rem1 - hoQty` from `s2`. -/
def HandPhase (d m pB pS sub : Ptr) (key : UInt64) (aw : UInt8) (px fc mid rem1 : UInt64) (s t : SvmState) :
    Prop :=
  (rem1 > 0 → ∃ remS remB sRS sRB s2,
    legCloseCapU64 m pS mid SIDE_LONG s = .ok remS sRS ∧ legCloseCapU64 m pB mid SIDE_SHORT sRS = .ok remB sRB ∧
    StackRoom s 8 ∧ StackRoom sRS 8 ∧
    ((remS > 0 ∧ SubRun d m pS pB sub
        ⟨key, 2, aw, hoQty rem1 remS remB, px, fc⟩ sRB s2) ∨
      (¬ remS > 0 ∧ remB > 0 ∧ SubRun d m pB pS sub
        ⟨key, 3, aw, hoQty rem1 remS remB, px, fc⟩ sRB s2) ∨
      (¬ remS > 0 ∧ ¬ remB > 0 ∧ s2 = sRB)) ∧
    OpenPhase d m pB pS sub key aw px fc (rem1 - hoQty rem1 remS remB) s2 t) ∧
  (¬ rem1 > 0 → OpenPhase d m pB pS sub key aw px fc rem1 s t)

/-- The residual opening, stepped once. -/
theorem jp_run {d m pB pS sub : Ptr} (qf : QuadFrame d m pB pS) {key px fc rem2 : UInt64} {aw : UInt8} {s t : SvmState}
    (room : StackRoom s 1056) (hSubLo : s.stackSp.toNat ≤ sub.toNat)
    (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat) (inv : ArgsKept sub key aw px fc s)
    (h : tailJp d m pB pS sub rem2 s = .ok () t) :
    OpenPhase d m pB pS sub key aw px fc rem2 s t ∧ StackStep s t 1056 := by
  unfold tailJp at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hp, h⟩ | ⟨hn, h⟩
  · obtain ⟨u, sr, st, -, hk⟩ := sub_run (k := pure) qf room hSubLo hSubHi inv
      (by simpa only [bind_pure] using h)
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hk
    exact ⟨⟨fun _ => sr, fun hn => absurd hp hn⟩, st⟩
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨⟨fun hp => absurd hp hn, fun _ => rfl⟩, KernelSpecs.stackStep_mono (StackStep.refl _ 0) (by decide)⟩

/-- The hand-off stage and the residual opening, stepped once. -/
theorem tail_run {d m pB pS sub : Ptr} (qf : QuadFrame d m pB pS) {key px fc mid rem1 : UInt64} {aw : UInt8}
    {s t : SvmState} (room : StackRoom s 2128) (hSubLo : s.stackSp.toNat ≤ sub.toNat)
    (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat) (inv : ArgsKept sub key aw px fc s)
    (h : nettedTail d m pB pS sub mid rem1 s = .ok () t) :
    HandPhase d m pB pS sub key aw px fc mid rem1 s t ∧ StackStep s t 2128 := by
  unfold nettedTail at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hp, h⟩ | ⟨hn, h⟩
  · obtain ⟨remS, sRS, hCS, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨fS, stS⟩ := legCap_frame (room.mono (by decide)) hCS
    have rS := stS.room_after (need := 2120) room
    obtain ⟨remB, sRB, hCB, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨fB, stB⟩ := legCap_frame (rS.mono (by decide)) hCB
    have rB := stB.room_after (need := 2112) rS
    have lo : sRB.stackSp.toNat ≤ sub.toNat := Nat.le_trans stB.2 (Nat.le_trans stS.2 hSubLo)
    have kS := args_kept qf hSubLo hSubHi (fS.mem.weaken fun _ => False.elim)
    have kB := args_kept qf (Nat.le_trans stS.2 hSubLo) hSubHi (fB.mem.weaken fun _ => False.elim)
    have invB : ArgsKept sub key aw px fc sRB := by
      unfold ArgsKept
      rw [kB, kS]
      exact inv
    have st0 := stS.trans stB
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hS, h⟩ | ⟨hS, h⟩
    · obtain ⟨s2, sr, st, inv2, h⟩ := sub_run qf.swap (rB.mono (by decide)) lo hSubHi invB h
      obtain ⟨op, st3⟩ := jp_run qf (st.room_after (need := 1056) rB) (Nat.le_trans st.2 lo) hSubHi inv2 h
      have e : hoQty rem1 remS remB = if rem1 < remS then rem1 else remS := ite_eq_left hS
      exact ⟨⟨fun _ => ⟨remS, remB, sRS, sRB, s2, hCS, hCB, room.mono (by decide), rS.mono (by decide),
        Or.inl ⟨hS, e ▸ sr⟩, e ▸ op⟩, fun hn => absurd hp hn⟩,
        KernelSpecs.stackStep_mono ((st0.trans st).trans st3) (by decide)⟩
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hB, h⟩ | ⟨hB, h⟩
    · obtain ⟨s2, sr, st, inv2, h⟩ := sub_run qf (rB.mono (by decide)) lo hSubHi invB h
      obtain ⟨op, st3⟩ := jp_run qf (st.room_after (need := 1056) rB) (Nat.le_trans st.2 lo) hSubHi inv2 h
      have e : hoQty rem1 remS remB = if rem1 < remB then rem1 else remB :=
        (ite_eq_right hS).trans (ite_eq_left hB)
      exact ⟨⟨fun _ => ⟨remS, remB, sRS, sRB, s2, hCS, hCB, room.mono (by decide), rS.mono (by decide),
        Or.inr (Or.inl ⟨hS, hB, e ▸ sr⟩), e ▸ op⟩, fun hn => absurd hp hn⟩,
        KernelSpecs.stackStep_mono ((st0.trans st).trans st3) (by decide)⟩
    · obtain ⟨op, st3⟩ := jp_run qf (rB.mono (by decide)) lo hSubHi invB h
      have e : rem1 - hoQty rem1 remS remB = rem1 := by
        unfold hoQty
        rw [ite_eq_right hS, ite_eq_right hB]
        exact UInt64.sub_zero _
      exact ⟨⟨fun _ => ⟨remS, remB, sRS, sRB, sRB, hCS, hCB, room.mono (by decide), rS.mono (by decide),
        Or.inr (Or.inr ⟨hS, hB, rfl⟩), e.symm ▸ op⟩, fun hn => absurd hp hn⟩,
        KernelSpecs.stackStep_mono (st0.trans st3) (by decide)⟩
  · obtain ⟨op, st⟩ := jp_run qf (room.mono (by decide)) hSubLo hSubHi inv h
    exact ⟨⟨fun hp => absurd hp hn, fun _ => op⟩, KernelSpecs.stackStep_mono st (by decide)⟩

/-- Wide-close flag in the sub-args after the optional `mode = 1` stage: the caller's flag when that
    stage ran (it is written there only), else the unwritten byte of the fresh stack struct. -/
def awAfter (aw : UInt8) (sub : Ptr) (s0 : SvmState) (cb : UInt64) : UInt8 :=
  if cb > 0 then aw else (TradeArgs.read s0 sub).allowWideClose

/-- Exact `cBoth = min qty (min closeB closeS)`. -/
def cBoth (qty closeB closeS : UInt64) : UInt64 := minU qty (minU closeB closeS)

/-- A successful `tradeNettedCore` (`pB` buyer, `pS` seller) as its exact chain: the two close caps
    (`sA`, `sB`), the sub-args allocation and its three once-written fields (`s0`), the optional
    `mode = 1` sub-call (`s1`, seller first), then the hand-off stage and residual opening. -/
structure NettedRun (d m pB pS : Ptr) (key qty px fc : UInt64) (aw : UInt8) (s t : SvmState) (sub : Ptr)
    (closeB closeS : UInt64) (sA sB s0 s1 : SvmState) : Prop where
  qtyPos : qty > 0
  capB : legCloseCapU64 m pB (Market.read s m).marketId SIDE_SHORT s = .ok closeB sA
  capS : legCloseCapU64 m pS (Market.read s m).marketId SIDE_LONG sA = .ok closeS sB
  roomA : StackRoom sA 3360
  subLo : s0.stackSp.toNat ≤ sub.toNat
  subHi : sub.toNat + 40 = sB.stackSp.toNat
  init : ArgsKept sub key (TradeArgs.read s0 sub).allowWideClose px fc s0
  initMem : MemStackOr sB s0 (fun _ => False)
  initSlot : s0.slot = sB.slot
  room0 : StackRoom s0 3312
  close : cBoth qty closeB closeS > 0 →
    SubRun d m pS pB sub ⟨key, 1, aw, cBoth qty closeB closeS, px, fc⟩ s0 s1
  noClose : ¬ cBoth qty closeB closeS > 0 → s1 = s0
  hand : HandPhase d m pB pS sub key (awAfter aw sub s0 (cBoth qty closeB closeS)) px fc (Market.read s m).marketId
    (qty - cBoth qty closeB closeS) s1 t
  total : StackStep s t 3368

/-- `tradeNettedCore`, stepped once: every successful run factors as a `NettedRun`. -/
theorem tradeNettedCore_run {d m pB pS args : Ptr} {aw : UInt8} {key qty px fc : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pB pS) (room : StackRoom s 3368)
    (hKey : s.readU64 (args + TradeArgs.mktKeyOff) = key)
    (hAw : s.readU8 (args + TradeArgs.allowWideCloseOff) = aw)
    (hQty : s.readU64 (args + TradeArgs.qtyOff) = qty)
    (hPx : s.readU64 (args + TradeArgs.execPriceOff) = px)
    (hFc : s.readU64 (args + TradeArgs.freshCtxOff) = fc)
    (h : tradeNettedCore d m pB pS args s = .ok () t) :
    ∃ sub closeB closeS sA sB s0 s1, NettedRun d m pB pS key qty px fc aw s t sub closeB closeS sA sB s0 s1 := by
  subst hKey hAw hQty hPx hFc
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU8_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨hQ, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨mid, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : mid = (Market.read s m).marketId := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨closeB, sA, hCB, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fA, stA⟩ := legCap_frame (room.mono (by decide)) hCB
  have rA := stA.room_after (need := 3360) room
  obtain ⟨closeS, sB, hCS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fB, stB⟩ := legCap_frame (rA.mono (by decide)) hCS
  have rB := stB.room_after (need := 3352) rA
  clear e
  have hHi := rB.2
  have hLo := rB.1
  svm_symexec h 4
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have hSubLo : sB₄.stackSp.toNat ≤ subArgs.toNat := by
    rw [hsB₄, hsB₃, hsB₂, hsB₁]
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SymExec.withStackSp]
    exact Nat.le_refl _
  have i1 : sB₄.readU64 (subArgs + TradeArgs.mktKeyOff) = s.readU64 (args + TradeArgs.mktKeyOff) := by
    svm_frame_close
  have i2 : sB₄.readU64 (subArgs + TradeArgs.execPriceOff) = s.readU64 (args + TradeArgs.execPriceOff) := by
    svm_frame_close
  have i3 : sB₄.readU64 (subArgs + TradeArgs.freshCtxOff) = s.readU64 (args + TradeArgs.freshCtxOff) := by
    svm_frame_close
  have inv : ArgsKept subArgs (s.readU64 (args + TradeArgs.mktKeyOff)) (TradeArgs.read sB₄ subArgs).allowWideClose
      (s.readU64 (args + TradeArgs.execPriceOff)) (s.readU64 (args + TradeArgs.freshCtxOff)) sB₄ := ⟨i1, rfl, i2, i3⟩
  have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat sB sB₄ (fun _ => False) := by svm_frame_close
  have r0 := hstack.room_after (need := 3312) rB
  have stPre := (stA.trans stB).trans hstack
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hp, h⟩ | ⟨hn, h⟩
  · obtain ⟨s1, sr, st, inv1, h⟩ := sub_run1 qf.swap (r0.mono (by decide)) hSubLo hSubHi inv h
    obtain ⟨hand, stT⟩ := tail_run qf (st.room_after (need := 2256) r0 |>.mono (by decide))
      (Nat.le_trans st.2 hSubLo) hSubHi inv1 h
    have ea : awAfter (s.readU8 (args + TradeArgs.allowWideCloseOff)) subArgs sB₄
        (cBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS) = s.readU8 (args + TradeArgs.allowWideCloseOff) :=
      ite_eq_left hp
    exact ⟨subArgs, closeB, closeS, sA, sB, sB₄, s1, of_decide_eq_true hQ, hCB, hCS, rA, hSubLo, halloc, inv,
      hF.to_memStackOr (Nat.le_refl _), hframe.slotEq, r0, fun _ => sr, fun hx => absurd hp hx, ea.symm ▸ hand,
      KernelSpecs.stackStep_mono ((stPre.trans st).trans stT) (by decide)⟩
  · obtain ⟨hand, stT⟩ := tail_run qf (r0.mono (by decide)) hSubLo hSubHi inv h
    have ea : awAfter (s.readU8 (args + TradeArgs.allowWideCloseOff)) subArgs sB₄
        (cBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS) = (TradeArgs.read sB₄ subArgs).allowWideClose :=
      ite_eq_right hn
    exact ⟨subArgs, closeB, closeS, sA, sB, sB₄, sB₄, of_decide_eq_true hQ, hCB, hCS, rA, hSubLo, halloc, inv,
      hF.to_memStackOr (Nat.le_refl _), hframe.slotEq, r0, fun hx => absurd hx hn, fun _ => rfl, ea.symm ▸ hand,
      KernelSpecs.stackStep_mono (stPre.trans stT) (by decide)⟩
end Percolator.Verify.AbstractExactCoreSpecTradeNetted

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeNetted."
