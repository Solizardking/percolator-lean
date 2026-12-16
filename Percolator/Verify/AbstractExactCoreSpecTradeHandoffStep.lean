import Percolator.Verify.AbstractExactCoreSpecTradeHandoffSteps
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `tradeCore` in `mode = 2 / 3` (position hand-off) (Issue #171, keystone)

`tradeCore_handoff_run` steps the compiled kernel ONCE for the two hand-off modes and returns the run
as an explicit chain of intermediate states (`HandoffTrace`) linked by the exact kernel calls with
their exact arguments in source order (`TradeHandoffRun`), together with the stack room available
at every link (`HandoffRooms`). Consumers apply per-kernel facts to the links without unfolding
`tradeCore` again.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3 AbstractPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs AbstractExactCoreSpecSpread AbstractExactCoreSpecTradeHandoffSteps

/-- Intermediate states and stack-computed values of a hand-off run, in source order. -/
structure HandoffTrace where
  /-- States after: clock, buyer slot allocation, seller settle, buyer settle, transfer amount,
      remaining-cap guard, seller debit, spread, fee amount, fee block, buyer credit, buyer margin
      check, seller margin check. -/
  (s1 sAl sS1 sS2 sCap sD sDb sSp sM sFee sCr sIm1 sIm2 : SvmState)
  /-- Seller slot, buyer slot, the two settle returns, the transferred raw basis, the fee. -/
  (slotSell slotBuy r1 r2 rawXfer fee : UInt64)

/-- Market id used for the slot lookups (read after the clock). -/
def HandoffTrace.mid (x : HandoffTrace) (m : Ptr) : UInt64 := (Market.read x.s1 m).marketId

/-- Open interest of the handed-off side, read before the slot allocation and both settles. -/
def HandoffTrace.oi (x : HandoffTrace) (m : Ptr) (mode : UInt8) : UInt64 := sideOi (Market.read x.s1 m) mode

/-- Market raw basis of the handed-off side, read before the slot allocation and both settles. -/
def HandoffTrace.raw (x : HandoffTrace) (m : Ptr) (mode : UInt8) : UInt64 := sideRaw (Market.read x.s1 m) mode

/-- Seller leg raw basis, read after both settles. -/
def HandoffTrace.rSell (x : HandoffTrace) (pL : Ptr) : UInt64 := (Leg.read x.sS2 (legPtrAt pL x.slotSell)).rawBasis

/-- Mark price, read after the spread. -/
def HandoffTrace.mark (x : HandoffTrace) (m : Ptr) : UInt64 := (Market.read x.sSp m).markPrice

/-- Trade fee rate, read after the spread. -/
def HandoffTrace.bps (x : HandoffTrace) (m : Ptr) : UInt64 := (Market.read x.sSp m).tradeFeeBps

/-- A successful `tradeCore` hand-off (`pL` seller, `pS` buyer) as its exact chain of kernel calls. -/
structure TradeHandoffRun (d m pL pS : Ptr) (mode : UInt8) (key qty px fc : UInt64) (s t : SvmState)
    (x : HandoffTrace) : Prop where
  qtyPos : qty > 0
  status : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN
  clock : Percolator.Core.Kernels.getClockSlot s = .ok s.slot x.s1
  clockStep : StepOKB s x.s1 40
  oracle : (Market.read s m).status = STATUS_ACTIVE → checkOracleFresh m s.slot x.s1 = .ok () x.s1
  oiGuard : x.oi m mode > 0 ∧ qty ≤ x.oi m mode
  find : findLegLoop pL (x.mid m) 0 x.s1 = .ok x.slotSell x.s1
  sellLt : x.slotSell.toNat < 8
  sellKey : (Leg.read x.s1 (legPtrAt pL x.slotSell)).market = readPubkey x.s1 key
  sellSide : (Leg.read x.s1 (legPtrAt pL x.slotSell)).side = hoSide mode
  alloc : findOrAllocLegSlot pS key (x.mid m) x.s1 = .ok x.slotBuy x.sAl
  buyLt : x.slotBuy.toNat < 8
  buySide : (Leg.read x.sAl (legPtrAt pS x.slotBuy)).side = SIDE_FLAT ∨
    (Leg.read x.sAl (legPtrAt pS x.slotBuy)).side = hoSide mode
  settleSell : settleAndRefreshLeg d m pL x.slotSell s.slot false x.sAl = .ok x.r1 x.sS1
  settleBuy : settleAndRefreshLeg d m pS x.slotBuy s.slot false x.sS1 = .ok x.r2 x.sS2
  cap : sideCapAndRedU64 (x.oi m mode) (x.raw m mode) (x.rSell pL) qty x.sS2 = .ok x.rawXfer x.sCap
  capStep : StepOK x.sS2 x.sCap 16
  capVal : x.rawXfer.toNat = sideRedNat (x.oi m mode) (x.raw m mode) (x.rSell pL) qty
  capGuards : (qty.toNat ≤ (x.oi m mode).toNat ∧ 0 < (x.rSell pL).toNat ∧ 0 < (x.raw m mode).toNat) ∧
    qty.toNat ≤ sideCapNat (x.oi m mode) (x.raw m mode) (x.rSell pL) ∧ 0 < x.rawXfer.toNat ∧
    x.rawXfer.toNat ≤ (x.rSell pL).toNat ∧ x.rawXfer.toNat ≤ (x.raw m mode).toNat
  dustStep : StepOK x.sCap x.sD 8
  dust : x.rSell pL - x.rawXfer > 0 → 0 < closeCapNat (x.rSell pL - x.rawXfer) (x.oi m mode) (x.raw m mode)
  debit : debitLegRaw m pL x.slotSell x.rawXfer s.slot x.sD = .ok () x.sDb
  spreadLong : mode = 2 → applyExecSpread m pS pL qty px true x.sDb = .ok () x.sSp
  spreadShort : mode ≠ 2 → applyExecSpread m pL pS qty px true x.sDb = .ok () x.sSp
  feeVal : x.fee.toNat = marginReqNat qty.toNat (x.mark m).toNat (x.bps m).toNat
  feeStep : StepOK x.sSp x.sM 16
  feeBlock : HandoffFee d m pL pS qty px (x.mark m) (x.oi m mode) x.fee x.sM x.sFee
  credit : creditLegRaw m pS x.slotBuy (hoSide mode) x.rawXfer s.slot x.sFee = .ok () x.sCr
  imBuy : requirePortfolioIm pS fc s.slot x.sCr = .ok () x.sIm1
  imSell : SellerIm pL mode px (x.mark m) fc s.slot x.sIm1 x.sIm2
  free : freeLegIfEmpty pL x.slotSell x.sIm2 = .ok () t

/-- Stack room at every link of a hand-off run started with `StackRoom s 1056`, the stack steps of
    the spread and of the fee block, and the total stack step. -/
structure HandoffRooms (s t : SvmState) (x : HandoffTrace) : Prop where
  r1 : StackRoom x.s1 1016
  rAl : StackRoom x.sAl 1016
  rS1 : StackRoom x.sS1 960
  rS2 : StackRoom x.sS2 904
  rCap : StackRoom x.sCap 888
  rD : StackRoom x.sD 880
  rDb : StackRoom x.sDb 840
  rSp : StackRoom x.sSp 824
  rM : StackRoom x.sM 808
  rFee : StackRoom x.sFee 808
  rCr : StackRoom x.sCr 768
  rIm1 : StackRoom x.sIm1 448
  rIm2 : StackRoom x.sIm2 128
  stSpread : StackStep x.sDb x.sSp 16
  stFeeBlock : StackStep x.sM x.sFee 0
  tail : StackStep x.sD t 752
  total : StackStep s t 1056

/-- `tradeCore` in `mode = 2 / 3`, stepped once: every successful run factors as a `TradeHandoffRun`. -/
theorem tradeCore_handoff_run {d m pL pS args : Ptr} {mode : UInt8} {key qty px fc : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056) (hm : mode = 2 ∨ mode = 3)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = mode)
    (hKey : s.readU64 (args + TradeArgs.mktKeyOff) = key)
    (hQty : s.readU64 (args + TradeArgs.qtyOff) = qty)
    (hPx : s.readU64 (args + TradeArgs.execPriceOff) = px)
    (hFc : s.readU64 (args + TradeArgs.freshCtxOff) = fc)
    (h : tradeCore d m pL pS args s = .ok () t) :
    ∃ x : HandoffTrace, TradeHandoffRun d m pL pS mode key qty px fc s t x ∧ HandoffRooms s t x := by
  have flags : (mode == 0) = false ∧ (mode == 1) = false ∧ ((mode == 2) || (mode == 3)) = true := by
    rcases hm with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hm0, hm1, hm23⟩ := flags
  subst hMode hKey hQty hPx hFc
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU8_ok_iff ..).mp e).1
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨hQ, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨st, hst, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : st = (Market.read s m).status := ((loadU8_ok_iff ..).mp hst).1
  obtain ⟨cur, s1, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, okClk⟩ := getClockSlot_stepB (room.mono (by decide)) hClk
  have r1 := okClk.1.room_after (need := 1016) room
  obtain ⟨mid, hMidR, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : mid = (Market.read s1 m).marketId := ((loadU64_ok_iff ..).mp hMidR).1
  rw [hm0, hm1, hm23] at h
  obtain ⟨hStOk, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hOr, h⟩ := oracle_cont h
  obtain ⟨oi, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨rM, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  rw [(side_reads s1 m _).1, (side_reads s1 m _).2] at h
  obtain ⟨hOi, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨iL, hFindL, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨AbstractLiqMode1Base.findLegLoop_pureM _ _ _⟩) h
  obtain ⟨hLtL, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨⟨⟩, hReqML, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨AbstractLiqMode1Base.legRequireMarket_pure _ _ _⟩) h
  obtain ⟨sSell, hSideL1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hSideEq, h⟩ := SvmPeel.bind_require_ok h
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtL)
  obtain ⟨iS, sAl, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, -, -, -, -, -, hspA, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ hAlloc
  have rAl := (PeelFrameAuto.StackStep.of_sp_eq 0 hspA).room_after (need := 1016) r1
  obtain ⟨sBuy, hSBuy, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : sBuy = (Leg.read sAl (legPtrAt pS iS)).side := ((loadU8_ok_iff ..).mp hSBuy).1
  obtain ⟨hSBuyOk, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rr1, sS1, hSL, h⟩ := (bind_ok_iff ..).mp h
  have stSL := (settleAndRefreshLeg_frame qf.pfL hiL (rAl.mono (by decide)) hSL).stack
  have rS1 := stSL.room_after (need := 960) rAl
  obtain ⟨rr2, sS2, hSS, h⟩ := (bind_ok_iff ..).mp h
  have stSS := (settleAndRefreshLeg_frame qf.pfS hiS (rS1.mono (by decide)) hSS).stack
  have rS2 := stSS.room_after (need := 904) rS1
  obtain ⟨rSell, hrSell, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : rSell = (Leg.read sS2 (legPtrAt pL iL)).rawBasis := ((loadU64_ok_iff ..).mp hrSell).1
  obtain ⟨rawXfer, sCap, hSC, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨gC1, hCapV, okSC, gC2, gC3⟩ := sideCapAndRedU64_exact (rS2.mono (by decide)) hSC
  have stSC := okSC.1
  have rCap := stSC.room_after (need := 888) rS2
  obtain ⟨sD, okD, hDust, h⟩ := dust_cont (rCap.mono (by decide)) h
  have rD := okD.1.room_after (need := 880) rCap
  obtain ⟨_, sDb, hDeb, h⟩ := (bind_ok_iff ..).mp h
  have stDeb := (AbstractKernelInvPfl.rawLeg_frame (side := none) qf.pfL hiL (rD.mono (by decide)) hDeb).stack
  have rDb := stDeb.room_after (need := 840) rD
  obtain ⟨sSp, hSpL, hSpS, stSp, h⟩ := spread_cont qf (rDb.mono (by decide)) h
  have rSp := stSp.room_after (need := 824) rDb
  obtain ⟨mp, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : mp = (Market.read sSp m).markPrice := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨bps, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : bps = (Market.read sSp m).tradeFeeBps := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨fee, sM, hFee, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFeeV, okFee⟩ := computeMarginReq_spec (rSp.mono (by decide)) hFee
  have rM := okFee.1.room_after (need := 808) rSp
  obtain ⟨sFee, hFB, stFB, h⟩ := fee_cont qf h
  have rFee := stFB.room_after (need := 808) rM
  obtain ⟨_, sCr, hCr, h⟩ := (bind_ok_iff ..).mp h
  have stCr := (AbstractKernelInvPfl.rawLeg_frame (side := some _) qf.pfS hiS (rFee.mono (by decide)) hCr).stack
  have rCr := stCr.room_after (need := 768) rFee
  obtain ⟨sIm1, sIm2, hIm1, stIm1, hIm2, stIm2, hFL⟩ := im_cont qf (rCr.mono (by decide)) h
  have rIm1 := stIm1.room_after (need := 448) rCr
  have rIm2 := stIm2.room_after (need := 128) rIm1
  have stFL : StackStep sIm2 t 0 :=
    PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres qf.pfL hiL hFL).2.2.2.2.2.2.1
  have hOi' := Bool.and_eq_true_iff.mp hOi
  have hSt := Bool.or_eq_true_iff.mp hStOk
  have hBuy := Bool.or_eq_true_iff.mp hSBuyOk
  have stT : StackStep sD t 752 := KernelSpecs.stackStep_mono
    (((((((stDeb.trans stSp).trans okFee.1).trans stFB).trans stCr).trans stIm1).trans stIm2).trans stFL) (by decide)
  have stA := (((okClk.1.trans (PeelFrameAuto.StackStep.of_sp_eq 0 hspA)).trans stSL).trans stSS).trans stSC
  have stB := ((((stA.trans okD.1).trans stDeb).trans stSp).trans okFee.1).trans stFB
  have total : StackStep s t 1056 :=
    KernelSpecs.stackStep_mono ((((stB.trans stCr).trans stIm1).trans stIm2).trans stFL) (by decide)
  exact ⟨⟨s1, sAl, sS1, sS2, sCap, sD, sDb, sSp, sM, sFee, sCr, sIm1, sIm2, iL, iS, rr1, rr2, rawXfer, fee⟩,
    ⟨of_decide_eq_true hQ, hSt.imp beq_iff_eq.mp beq_iff_eq.mp, hClk, okClk, hOr,
      ⟨of_decide_eq_true hOi'.1, of_decide_eq_true hOi'.2⟩, hFindL, hiL,
      ((Leg.require_market_ok_iff ..).mp hReqML).1,
      ((loadU8_ok_iff ..).mp hSideL1).1.symm.trans (beq_iff_eq.mp hSideEq), hAlloc, hiS,
      hBuy.imp beq_iff_eq.mp beq_iff_eq.mp, hSL, hSS, hSC, okSC, hCapV,
      ⟨gC1, gC2, gC3⟩, okD, hDust, hDeb, hSpL, hSpS, hFeeV, okFee, hFB, hCr, hIm1, hIm2, hFL⟩,
    ⟨r1, rAl, rS1, rS2, rCap, rD, rDb, rSp, rM, rFee, rCr, rIm1, rIm2, stSp, stFB, stT, total⟩⟩

end Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep."
