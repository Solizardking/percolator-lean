import Percolator.Verify.TypedWinnerFrontedMultiLegStep
import Percolator.Verify.TypedWinnerFrontedMultiLegSetup
import Percolator.Verify.TypedTradeCloseStep
import LeanSVM.Verify.Hygiene

/-!
Concrete record values, `mStateCore` readback, `SettledMultiHyps`, `OpenSiblingLegsPre`,
`WinnerFrontedSplPre`, `mPost1`, and `concreteTypedWorld.Inv mChain0` for Issue #168 Witness 1
(2-leg Long BTC + Short ETH, `takerIsLong = 1`, `maxFrontBps = 5000`, `insFronted = 10_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegVals

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto LeanSVM.Verify.HandlerAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeCloseStep (findLegLoop_slot0)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedWinnerFrontedSetup Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core
open Percolator.Verify.TypedWinnerFrontedMultiLegSetup
open Percolator.Verify.TypedWinnerFrontedMultiLegFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegStep
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedChainComposition

def mD0Val : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := fMintKey, vaultPda := fVaultKey, nextMarketId := 3, nextPortfolioId := 3
    vaultBalance := 670000, totalCapital := 650000, totalInsurance := 20000
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

def mM0Val : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 5000, marketId := 1
    dex := fDexKey, oracleAuth := fOracleKey, markPrice := 1000000, lastOracleSlot := 99
    windDownSlot := 0, exitWindow := 100, maxStaleness := 1000, imBps := 1000, mmBps := 500
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 1000, maxOi := 10000000
    realizedPool := 0, insurance := 10000, totalPosPnl := 0, totalInsShares := 0
    oiLong := 1000000, oiShort := 1000000, rawBasisLong := 1000000, rawBasisShort := 1000000
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO + 50000000, kShort := K_ZERO - 50000000
    resolvedNum := 0, resolvedDen := 0, activeLegs := 2, minMm := 1000, rewardAccrued := 0
    rewardRecipient := fRewardRecip, fundingCfg := 0, premiumEwma := 0, insFronted := 10000
    insuranceAuth := Pubkey.zero, buffer := 0, bufferAuth := Pubkey.zero, cumFronted := 10000
    cumRepaid := 0, cumBadDebtPaid := 0 }

def mHL0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 100000
    dex := fDexKey, owner := fOwnerWKey, capital := 200000, totalMm := 100000
    totalIm := 200000, matcherCtx := Pubkey.zero }

def mHS0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 2, totalLockedMm := 50000
    dex := fDexKey, owner := fLpOwnerKey, capital := 300000, totalMm := 50000
    totalIm := 100000, matcherCtx := fMatcherCtxKey }

def mLegVal (side : UInt8) : Leg :=
  { active := 1, side := side, bankruptMark := 0, postOracle := 0, marketId := 1
    market := fMktKey, rawBasis := 1000000, entryK := K_ZERO, posPnl := 0
    cachedMm := 50000, cachedIm := 100000, lastRefreshSlot := 100, lockedMm := 50000 }

def mLL0Val : Leg := mLegVal SIDE_LONG
def mLS0Val : Leg := mLegVal SIDE_SHORT

theorem mWriteFacts :
    MemBelowBoundOr STACK_MEM_HI.toNat mStateLoop mStateCore (fun _ => False) ∧
    mStateCore.stackSp = mStateLoop.stackSp ∧ mStateCore.slot = mStateLoop.slot ∧
    mStateCore.readU64 (mOffer0.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr mOffer0.mkt ∧
    mStateCore.readU8 (mOffer0.argsBuf + TradeArgs.modeOff) = mOffer0.mode ∧
    mStateCore.readU8 (mOffer0.argsBuf + TradeArgs.allowWideCloseOff) =
      (if mOffer0.limitPrice != 0 then 1 else 0) ∧
    mStateCore.readU64 (mOffer0.argsBuf + TradeArgs.qtyOff) = 1000000 ∧
    mStateCore.readU64 (mOffer0.argsBuf + TradeArgs.execPriceOff) = 1000000 ∧
    mStateCore.readU64 (mOffer0.argsBuf + TradeArgs.freshCtxOff) =
      mStateLoop.readU64 (mOffer0.argsBuf + TradeArgs.freshCtxOff) :=
  matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans mTailReady.argsBound mTailVals.2.1) (Nat.le_refl _) mWrite_ok

theorem mStateCore_slot : mStateCore.slot = 100 :=
  mWriteFacts.2.2.1.trans (mTailReady.slot.trans mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private theorem mPreCoreFrame :
    MemStackOr mFastState0 mStateCore (dirtyData mBundle [⟨5, by decide⟩]) := by
  have hFrontMem : MemStackOr mFastState0 mStateM (fun _ => False) := by
    have hW := (TypedVaultLpOracleAmmFront.matcherFront_wire mBundle.hB (by decide)
      (mSerialize_eq_fast.symm ▸ mFront_ok)).2.2.2.2.2.2.2.2.2.2.2.1
    rw [mSerialize_eq_fast] at hW
    intro x hx
    exact hW x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
  have hWrMem : MemStackOr mStateLoop mStateCore (fun _ => False) := fun x hx =>
    mWriteFacts.1 x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) False.elim)
  exact (hFrontMem.weaken (fun _ h => False.elim h)).trans_same
    (mCpiFrame.trans_same ((mTailReady.frame.trans_same hWrMem).weaken (fun _ h => False.elim h)))

private theorem mMemEq_of_span {p : Ptr} {sz : UInt64} {x : Ptr}
    (hHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
      (ACC_MEM_LO + 53864).toNat + 1856 + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hx : inSpan p sz x) :
    mStateCore.mem x = mFastState0.mem x := by
  have hB5 : mBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hSz5 : (mBundle.acct ⟨5, by decide⟩).data.size = 1856 := by decide +kernel
  unfold inSpan at hx
  refine mPreCoreFrame x ?_
  intro h
  rcases h with hlt | ⟨j, hj, _, hIn⟩
  · omega
  · have hj5 : j = ⟨5, by decide⟩ := Fin.ext (List.mem_singleton.mp hj)
    subst hj5
    unfold inSpanNat at hIn
    rw [hB5, hSz5] at hIn
    omega

theorem mCore_reads :
    Dex.read mStateCore mFront.dData = mD0Val ∧
    Market.read mStateCore (AccountView.dataPtr mOffer0.mkt) = mM0Val ∧
    PortfolioHeader.read mStateCore mFront.takerData = mHL0Val ∧
    PortfolioHeader.read mStateCore mFront.lpData = mHS0Val ∧
    Leg.read mStateCore (legPtrAt mFront.takerData 0) = mLL0Val ∧
    Leg.read mStateCore (legPtrAt mFront.lpData 0) = mLS0Val ∧
    readPubkey mStateCore (AccountView.keyPtr mOffer0.mkt) = fMktKey := by
  have hT : mFront.takerData = ACC_MEM_LO + 10568 := by
    have h1 := mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [mPtrs_eq.2.2.2.2.2.1, mPtrs_eq.2.2.2.2.2.2.1] at h1
    exact h1
  have hL : mFront.lpData = ACC_MEM_LO + 32216 := by
    have h1 := mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [mPtrs_eq.2.2.2.2.2.1, mPtrs_eq.2.2.2.2.2.2.1] at h1
    exact h1
  rw [mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hT, hL, mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨
    (Dex.read_eq_of_mem_agree (by decide) fun _ hx => (mMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans
      (by decide +kernel),
    (Market.read_eq_of_mem_agree (by decide) fun _ hx =>
      (mMemEq_of_span (by decide) (Or.inr (by decide)) hx).symm).trans (by decide +kernel),
    (PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (mMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (mMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (Leg.read_eq_of_mem_agree (by decide) fun _ hx =>
      (mMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (Leg.read_eq_of_mem_agree (by decide) fun _ hx =>
      (mMemEq_of_span (by decide) (Or.inl (by decide)) hx).symm).trans (by decide +kernel),
    (readPubkey_eq_of_mem_agree (by decide) fun _ hx =>
      mMemEq_of_span (p := ACC_MEM_LO + 65976) (sz := 32) (by decide) (Or.inr (by decide)) hx).trans
      (by decide +kernel)⟩

theorem mFreshCtx_eq :
    mStateCore.readU64 (mOffer0.argsBuf + TradeArgs.freshCtxOff) = mStateC.stackSp - 40 := by
  rw [mWriteFacts.2.2.2.2.2.2.2.2, mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1, TradeArgs.freshCtxOff]
  exact matcherBackSetup_fresh ⟨mTailVals.1, mTailVals.2.1⟩ mTailReady.ctxAbove
    (Nat.le_trans mTailReady.ctxHi (by decide)) mSetup_ok

def mCoreHyps :
    SettledMultiHyps 752 1 mFront.dData (AccountView.dataPtr mOffer0.mkt)
      (offerLongPfl mFront.takerData mFront.lpData 1 mOffer0.takerIsLong)
      (offerShortPfl mFront.takerData mFront.lpData 1 mOffer0.takerIsLong)
      mOffer0.argsBuf mStateCore where
  D := mD0Val
  M := mM0Val
  HL := mHL0Val
  HS := mHS0Val
  LL := mLL0Val
  LS := mLS0Val
  slotL := 0
  slotS := 0
  mktKey := AccountView.keyPtr mOffer0.mkt
  qty := 1000000
  execPrice := 1000000
  freshCtx := mStateC.stackSp - 40
  allowWide := 0
  hiL := by decide
  hiS := by decide
  room := ⟨mWriteFacts.2.1.symm ▸ mTailReady.room.1, mWriteFacts.2.1.symm ▸ mTailReady.room.2⟩
  align := mWriteFacts.2.1.symm ▸ mTailReady.align
  modeRead := fun _ => mWriteFacts.2.2.2.2.1.trans mPtrs_eq.2.2.2.2.2.1
  argsRead := ⟨mWriteFacts.2.2.2.1,
    mWriteFacts.2.2.2.2.2.1.trans (by
      rw [mPtrs_eq.2.2.2.2.2.2.2.2]
      rfl),
    mWriteFacts.2.2.2.2.2.2.1, mWriteFacts.2.2.2.2.2.2.2.1, mFreshCtx_eq⟩
  cL := by
    rw [mPtrs_eq.2.2.2.2.2.2.1]
    exact ⟨mCore_reads.1, mCore_reads.2.1, mCore_reads.2.2.1, mCore_reads.2.2.2.2.1, MemStackOr.refl _ _⟩
  cS := by
    rw [mPtrs_eq.2.2.2.2.2.2.1]
    exact ⟨mCore_reads.1, mCore_reads.2.1, mCore_reads.2.2.2.1, mCore_reads.2.2.2.2.2.1, MemStackOr.refl _ _⟩
  statusOk := Or.inl rfl
  findL := by
    rw [mPtrs_eq.2.2.2.2.2.2.1]
    exact findLegLoop_slot0 mCore_reads.2.2.2.2.1 (by decide) rfl
  findS := by
    rw [mPtrs_eq.2.2.2.2.2.2.1]
    exact findLegLoop_slot0 mCore_reads.2.2.2.2.2.1 (by decide) rfl
  mktKeyL := mCore_reads.2.2.2.2.2.2.symm
  mktKeyS := mCore_reads.2.2.2.2.2.2.symm
  mktKeyValid := by
    rw [mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    decide
  mktKeyNotStack := by
    rw [mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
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
    refine ⟨by decide, ⟨by decide, fun _ => ⟨by decide, fun h => absurd h (by decide), by decide⟩⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  settleS := by
    refine ⟨by decide, ⟨by decide, fun h => absurd h (by decide)⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  fullMmL := by
    rw [mStateCore_slot]
    decide
  fullImL := by
    rw [mStateCore_slot]
    decide
  fullMmS := by
    rw [mStateCore_slot]
    decide
  fullImS := by
    rw [mStateCore_slot]
    decide
  fitsRedL := by
    rw [mStateCore_slot]
    unfold TypedGeneralLiveness.SyncFits
    decide
  fitsRedS := by
    rw [mStateCore_slot]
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

theorem mSplPre : WinnerFrontedSplPre fKeys mDexAcct fTokWAcct fMintAcct mVaultAcct where
  tokId := rfl
  splOwn := ⟨rfl, rfl, rfl⟩
  splSz := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  mintInit := by decide +kernel
  mintDec := by decide +kernel
  vaultSt := by decide +kernel
  destSt := by decide +kernel
  vaultMint := by decide +kernel
  destMint := by decide +kernel
  destOwner := by decide +kernel
  vaultNN := by decide +kernel
  destNN := by decide +kernel
  vaultAuth := by decide +kernel
  pda := by
    have hB : (Dex.readBytes mDexAcct.data).vaultBump = 255 := by decide +kernel
    rw [hB]
    exact concreteTypedWorld.hVaultDerived
  offCurve := concreteTypedWorld.hVaultOff
  vaultDelegate := fun h => absurd h (by decide +kernel)

#print axioms mCoreHyps
#print axioms mSplPre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegVals."

end Percolator.Verify.TypedWinnerFrontedMultiLegVals
