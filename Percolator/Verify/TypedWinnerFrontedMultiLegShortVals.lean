import Percolator.Verify.TypedWinnerFrontedMultiLegShortStep
import Percolator.Verify.TypedWinnerFrontedMultiLegVals
import LeanSVM.Verify.Hygiene

/-!
Concrete record values, `sStateCore` readback, and `SettledMultiHyps` for Issue #168 Witness 2
(2-leg Short BTC + Long ETH, `takerIsLong = 0`, `maxFrontBps = 5000`, `insFronted = 10_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegShortVals

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto LeanSVM.Verify.HandlerAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeCloseStep (findLegLoop_slot0)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedWinnerFrontedSetup Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegVals (mD0Val mM0Val mHL0Val mHS0Val mLL0Val mLS0Val)
open Percolator.Verify.TypedWinnerFrontedMultiLegShortStep

def sM0Val : Market :=
  { mM0Val with kLong := K_ZERO - 50000000, kShort := K_ZERO + 50000000 }

theorem sWriteFacts :
    MemBelowBoundOr STACK_MEM_HI.toNat sStateLoop sStateCore (fun _ => False) ∧
    sStateCore.stackSp = sStateLoop.stackSp ∧ sStateCore.slot = sStateLoop.slot ∧
    sStateCore.readU64 (sOffer0.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr sOffer0.mkt ∧
    sStateCore.readU8 (sOffer0.argsBuf + TradeArgs.modeOff) = sOffer0.mode ∧
    sStateCore.readU8 (sOffer0.argsBuf + TradeArgs.allowWideCloseOff) =
      (if sOffer0.limitPrice != 0 then 1 else 0) ∧
    sStateCore.readU64 (sOffer0.argsBuf + TradeArgs.qtyOff) = 1000000 ∧
    sStateCore.readU64 (sOffer0.argsBuf + TradeArgs.execPriceOff) = 1000000 ∧
    sStateCore.readU64 (sOffer0.argsBuf + TradeArgs.freshCtxOff) =
      sStateLoop.readU64 (sOffer0.argsBuf + TradeArgs.freshCtxOff) :=
  matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans sTailReady.argsBound sTailVals.2.1) (Nat.le_refl _) sWrite_ok

theorem sStateCore_slot : sStateCore.slot = 100 :=
  sWriteFacts.2.2.1.trans (sTailReady.slot.trans sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private theorem sPreCoreFrame :
    MemStackOr sFastState0 sStateCore (dirtyData sBundle [⟨5, by decide⟩]) := by
  have hFrontMem : MemStackOr sFastState0 sStateM (fun _ => False) := by
    have hW := (TypedVaultLpOracleAmmFront.matcherFront_wire sBundle.hB (by decide)
      (sSerialize_eq_fast.symm ▸ sFront_ok)).2.2.2.2.2.2.2.2.2.2.2.1
    rw [sSerialize_eq_fast] at hW
    intro x hx
    exact hW x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
  have hWrMem : MemStackOr sStateLoop sStateCore (fun _ => False) := fun x hx =>
    sWriteFacts.1 x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) False.elim)
  exact (hFrontMem.weaken (fun _ h => False.elim h)).trans_same
    (sCpiFrame.trans_same ((sTailReady.frame.trans_same hWrMem).weaken (fun _ h => False.elim h)))

private theorem sMemEq_of_span {p : Ptr} {sz : UInt64} {x : Ptr}
    (hHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
      (ACC_MEM_LO + 53864).toNat + 1856 + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hx : inSpan p sz x) :
    sStateCore.mem x = sFastState0.mem x := by
  have hB5 : sBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hSz5 : (sBundle.acct ⟨5, by decide⟩).data.size = 1856 := by decide +kernel
  unfold inSpan at hx
  refine sPreCoreFrame x ?_
  intro h
  rcases h with hlt | ⟨j, hj, _, hIn⟩
  · omega
  · have hj5 : j = ⟨5, by decide⟩ := Fin.ext (List.mem_singleton.mp hj)
    subst hj5
    unfold inSpanNat at hIn
    rw [hB5, hSz5] at hIn
    omega

theorem sCore_reads :
    Dex.read sStateCore sFront.dData = mD0Val ∧
    Market.read sStateCore (AccountView.dataPtr sOffer0.mkt) = sM0Val ∧
    PortfolioHeader.read sStateCore sFront.lpData = mHS0Val ∧
    PortfolioHeader.read sStateCore sFront.takerData = mHL0Val ∧
    Leg.read sStateCore (legPtrAt sFront.lpData 0) = mLL0Val ∧
    Leg.read sStateCore (legPtrAt sFront.takerData 0) = mLS0Val ∧
    readPubkey sStateCore (AccountView.keyPtr sOffer0.mkt) = fMktKey := by
  have hL : sFront.lpData = ACC_MEM_LO + 32216 := by
    have h1 := sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [sPtrs_eq.2.2.2.2.2.1, sPtrs_eq.2.2.2.2.2.2.1] at h1
    exact h1
  have hT : sFront.takerData = ACC_MEM_LO + 10568 := by
    have h1 := sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [sPtrs_eq.2.2.2.2.2.1, sPtrs_eq.2.2.2.2.2.2.1] at h1
    exact h1
  rw [sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hL, hT, sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨
    (Dex.read_eq_of_mem_agree (by decide) fun _ hx => (sMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans
      (by decide +kernel),
    (Market.read_eq_of_mem_agree (by decide) fun _ hx =>
      (sMemEq_of_span (by decide) (Or.inr (by decide)) hx).symm).trans (by decide +kernel),
    (PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (sMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (sMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (Leg.read_eq_of_mem_agree (by decide) fun _ hx =>
      (sMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (Leg.read_eq_of_mem_agree (by decide) fun _ hx =>
      (sMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (readPubkey_eq_of_mem_agree (by decide) fun _ hx =>
      sMemEq_of_span (p := ACC_MEM_LO + 65976) (sz := 32) (by decide) (Or.inr (by decide)) hx).trans
      (by decide +kernel)⟩

theorem sFreshCtx_eq :
    sStateCore.readU64 (sOffer0.argsBuf + TradeArgs.freshCtxOff) = sStateC.stackSp - 40 := by
  rw [sWriteFacts.2.2.2.2.2.2.2.2, sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1, TradeArgs.freshCtxOff]
  exact matcherBackSetup_fresh ⟨sTailVals.1, sTailVals.2.1⟩ sTailReady.ctxAbove
    (Nat.le_trans sTailReady.ctxHi (by decide)) sSetup_ok

def sCoreHyps :
    SettledMultiHyps 752 1 sFront.dData (AccountView.dataPtr sOffer0.mkt)
      (offerLongPfl sFront.takerData sFront.lpData 1 sOffer0.takerIsLong)
      (offerShortPfl sFront.takerData sFront.lpData 1 sOffer0.takerIsLong)
      sOffer0.argsBuf sStateCore where
  D := mD0Val
  M := sM0Val
  HL := mHS0Val
  HS := mHL0Val
  LL := mLL0Val
  LS := mLS0Val
  slotL := 0
  slotS := 0
  mktKey := AccountView.keyPtr sOffer0.mkt
  qty := 1000000
  execPrice := 1000000
  freshCtx := sStateC.stackSp - 40
  allowWide := 0
  hiL := by decide
  hiS := by decide
  room := ⟨sWriteFacts.2.1.symm ▸ sTailReady.room.1, sWriteFacts.2.1.symm ▸ sTailReady.room.2⟩
  align := sWriteFacts.2.1.symm ▸ sTailReady.align
  modeRead := fun _ => sWriteFacts.2.2.2.2.1.trans sPtrs_eq.2.2.2.2.2.1
  argsRead := ⟨sWriteFacts.2.2.2.1,
    sWriteFacts.2.2.2.2.2.1.trans (by
      rw [sPtrs_eq.2.2.2.2.2.2.2.2]
      rfl),
    sWriteFacts.2.2.2.2.2.2.1, sWriteFacts.2.2.2.2.2.2.2.1, sFreshCtx_eq⟩
  cL := by
    rw [sPtrs_eq.2.2.2.2.2.2.1]
    exact ⟨sCore_reads.1, sCore_reads.2.1, sCore_reads.2.2.1, sCore_reads.2.2.2.2.1, MemStackOr.refl _ _⟩
  cS := by
    rw [sPtrs_eq.2.2.2.2.2.2.1]
    exact ⟨sCore_reads.1, sCore_reads.2.1, sCore_reads.2.2.2.1, sCore_reads.2.2.2.2.2.1, MemStackOr.refl _ _⟩
  statusOk := Or.inl rfl
  findL := by
    rw [sPtrs_eq.2.2.2.2.2.2.1]
    exact findLegLoop_slot0 sCore_reads.2.2.2.2.1 (by decide) rfl
  findS := by
    rw [sPtrs_eq.2.2.2.2.2.2.1]
    exact findLegLoop_slot0 sCore_reads.2.2.2.2.2.1 (by decide) rfl
  mktKeyL := sCore_reads.2.2.2.2.2.2.symm
  mktKeyS := sCore_reads.2.2.2.2.2.2.symm
  mktKeyValid := by
    rw [sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    decide
  mktKeyNotStack := by
    rw [sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    intro x hx
    have hHi : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 65976).toNat := by decide
    unfold inSpan at hx
    omega
  actL := by decide
  actS := by decide
  sideL := rfl
  sideS := rfl
  oiLPos := by decide
  oiSPos := by decide
  adlL := by decide
  adlS := by decide
  mktL := by decide
  mktS := by decide
  qtyPos := by decide
  leL := by decide
  leS := by decide
  remPosL := by decide
  remPosS := by decide
  cntL := by decide
  cntS := by decide
  settleL := by
    refine ⟨by decide, ⟨by decide, fun h => absurd h (by decide)⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  settleS := by
    refine ⟨by decide, ⟨by decide, fun _ => ⟨by decide, fun _ => by decide, by decide⟩⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  fullMmL := by
    rw [sStateCore_slot]
    decide
  fullImL := by
    rw [sStateCore_slot]
    decide
  fullMmS := by
    rw [sStateCore_slot]
    decide
  fullImS := by
    rw [sStateCore_slot]
    decide
  fitsRedL := by
    rw [sStateCore_slot]
    unfold TypedGeneralLiveness.SyncFits
    decide
  fitsRedS := by
    rw [sStateCore_slot]
    unfold TypedGeneralLiveness.SyncFits
    decide
  clampOk := fun _ _ hNe => absurd rfl hNe
  sprBound := by decide
  payS := fun _ hGt => absurd hGt (by decide)
  recvL := fun _ hGt => absurd hGt (by decide)
  payL := fun _ hLt => absurd hLt (by decide)
  recvS := fun _ hLt => absurd hLt (by decide)
  freshNz := fun _ hNe => absurd rfl hNe
  multiGateL := fun _ hLt => absurd hLt (by decide)
  multiGateS := fun _ hGt => absurd hGt (by decide)

#print axioms sCoreHyps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegShortVals."

end Percolator.Verify.TypedWinnerFrontedMultiLegShortVals
