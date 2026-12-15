/-
  Percolator.Verify.AbstractOpenStepDelta — Opcode-tagged step-indexed `CoreStepDelta`,
  `OwnerScopedStepDelta`, `OwnerScopedValueTrace`, and data-equality equity/cleanliness lemmas.
-/
import Percolator.Verify.TypedOpenOwnerScopedHistory
import Percolator.Verify.TypedOpenStepOracle
import Percolator.Verify.TypedOpenStepMatcherTx
import Percolator.Verify.TypedOpenStepRefreshClaim
import Percolator.Verify.TypedOpenStepClearClaim
import Percolator.Verify.TypedOpenStepClaimTx
import Percolator.Verify.TypedOpenStepLiqTx
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractOpenStepDelta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreNoninterference
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1Headline Percolator.Verify.TypedOpenStepSimpleOracle
open Percolator.Verify.TypedOpenStepOracle Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherTx Percolator.Verify.TypedOpenStepRefreshClaim
open Percolator.Verify.TypedOpenStepClearClaim Percolator.Verify.TypedOpenStepClaimTx
open Percolator.Verify.TypedOpenStepLiqTx
section
attribute [local irreducible] MarkSettleEquityRule

private abbrev mktAt (c : AccountDb) (metas : List TxAccMeta) (h : 3 ≤ metas.length) : Market :=
  mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)

/-- Opcode-tagged, step-indexed value-level delta for a Core transaction on the real
`(w, c, c', metas, signers, ix, cpi)`, reading every market directly from `c` (and `c'` for oracle
updates). Every constructor is tagged with its exact opcode byte `byteArrayRead ix 0`. -/
inductive CoreStepDelta (w : TypedWorld) (c c' : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
    (pKey : Pubkey) (before after : ChainAcct) : Prop where
  | txReverted
      (hErr : ∃ e s', Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .err e s')
      (hDb : c' = c) (hSame : after = before) : CoreStepDelta w c c' metas signers ix cpi pKey before after
  | dataUnchanged (hLen : 1 ≤ ix.size) (hNotOracle : byteArrayRead ix 0 ≠ IxOp.updateOracle)
      (hNotTrade : byteArrayRead ix 0 ≠ IxOp.trade)
      (hOp : ∃ op : LiveOp, op ≠ .updateOracle ∧ op ≠ .trade ∧ byteArrayRead ix 0 = op.code)
      (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | unsignedTrade (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.trade)
      (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | unsignedDeposit (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositCollateral)
      (hCredit : PositiveCollateralDelta before after (byteArrayReadU64 ix 1)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | oracleUpdate (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.updateOracle)
      (hOwn : after.owner = before.owner) (hData : after.data = before.data)
      (b : TxSlotBundle c metas signers ix w.progId 2) (mPre mPost : ChainAcct)
      (hMPre : c.accts (b.key 0) = some mPre) (hMPost : c'.accts (b.key 0) = some mPost)
      (hOracle : OracleRules b.sPre ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩
        (mktOf mPre) (mktOf mPost)) : CoreStepDelta w c c' metas signers ix cpi pKey before after
  | refreshSettlement (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.refreshLeg)
      (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8) (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hRule : let mkt := mktAt c metas hM3
        (portfolioEquity after = portfolioEquity before ∧ ∀ j < 8, legEquity after j = legEquity before j) ∨
        (MarkSettleEquityRule mkt (legOf before i) 0 (portfolioEquity before) (portfolioEquity after) ∧
         MarkSettleEquityRule mkt (legOf before i) 0 (legEquity before i) (legEquity after i))) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | windDownClear (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
      (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8) (sf : UInt64)
      (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hSfLe : sf.toNat ≤ markLossNat (mktAt c metas hM3) (legOf before i))
      (hGate : let mkt := mktAt c metas hM3
        mkt.status = STATUS_WINDDOWN ∨ (if (legOf before i).side = SIDE_LONG then mkt.oiLong else mkt.oiShort) = 0)
      (hEqP : MarkSettleEquityRule (mktAt c metas hM3) (legOf before i) sf
        (portfolioEquity before) (portfolioEquity after))
      (hEqL : MarkSettleEquityRule (mktAt c metas hM3) (legOf before i) sf
        (legEquity before i) (legEquity after i)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | resolvedClaim (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.claimResolved)
      (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8) (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hRes : (mktAt c metas hM3).status = STATUS_RESOLVED)
      (hEqP : portfolioEquity after + (legOf before i).posPnl.toNat =
        portfolioEquity before + TypedTradeAndLiqSpecs.resolvedPayout (mktAt c metas hM3) (legOf before i))
      (hEqL : legEquity after i + (legOf before i).posPnl.toNat =
        legEquity before i + TypedTradeAndLiqSpecs.resolvedPayout (mktAt c metas hM3) (legOf before i)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | liquidation (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate)
      (hM7 : 7 ≤ metas.length) (slotIdx curSlot sf liqFee : UInt64) (sIn sSettle : SvmState)
      (hi : slotIdx.toNat < 8) (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hClock : Core.Kernels.getClockSlot (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok curSlot sIn)
      (hFind : findLegLoop (txDataPtr c metas signers 2) (mktAt c metas (by omega)).marketId 0 sIn = .ok slotIdx sIn)
      (hSettle : settleAndRefreshLeg (txDataPtr c metas signers 0) (txDataPtr c metas signers 1)
        (txDataPtr c metas signers 2) slotIdx curSlot (ixOptU8 ix 1 == 0) sIn = .ok sf sSettle)
      (hMode : ixOptU8 ix 1 = 0 ∨ ixOptU8 ix 1 = 1)
      (hSfLe : sf.toNat ≤ markLossNat (mktAt c metas (by omega)) (legOf before slotIdx.toNat))
      (hRawLe : (liqRawClose sf (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital
        (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm
        (ixOptU64 ix 2) (legOf before slotIdx.toNat).rawBasis).toNat ≤ (legOf before slotIdx.toNat).rawBasis.toNat)
      (hBaseLe : (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm.toNat ≤
        legEquityState sSettle (txDataPtr c metas signers 2) slotIdx)
      (hEqP : MarkSettleEquityRule (mktAt c metas (by omega)) (legOf before slotIdx.toNat) sf
        (portfolioEquity before) (portfolioEquityState sSettle (txDataPtr c metas signers 2)))
      (hEqL : MarkSettleEquityRule (mktAt c metas (by omega)) (legOf before slotIdx.toNat) sf
        (legEquity before slotIdx.toNat) (legEquityState sSettle (txDataPtr c metas signers 2) slotIdx))
      (hTrig : 0 < sf.toNat ∨ legEquityState sSettle (txDataPtr c metas signers 2) slotIdx <
        newMarginNat (legOf before slotIdx.toNat) (mktAt c metas (by omega)) (mktAt c metas (by omega)).mmBps)
      (hFee : liqFee.toNat = liqFeeExact
        (sideEffQtyNat (mktAt c metas (by omega)) (legOf before slotIdx.toNat).side
          (liqRawClose sf (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital
            (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm
            (ixOptU64 ix 2) (legOf before slotIdx.toNat).rawBasis))
        (mktAt c metas (by omega)).markPrice.toNat (mktAt c metas (by omega)).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital.toNat +
          (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm.toNat))
      (hPostP : portfolioEquity after + liqFee.toNat = portfolioEquityState sSettle (txDataPtr c metas signers 2))
      (hPostL : legEquity after slotIdx.toNat + liqFee.toNat =
        legEquityState sSettle (txDataPtr c metas signers 2) slotIdx)
      (hMode1 : ixOptU8 ix 1 = 1 → sf = 0 ∧ legEquityState sSettle (txDataPtr c metas signers 2) slotIdx <
        newMarginNat (legOf before slotIdx.toNat) (mktAt c metas (by omega)) (mktAt c metas (by omega)).mmBps) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | matcherFill (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.tradeWithMatcher)
      (hM7 : 7 ≤ metas.length) (hk1 : 1 ≤ (byteArrayRead ix 1).toNat) (hk8 : (byteArrayRead ix 1).toNat ≤ 8)
      (hkM : 6 + (byteArrayRead ix 1).toNat ≤ metas.length) (hTgt : pKey = (metas.get ⟨3, by omega⟩).key)
      (hDeleg : (pflOf before).matcherCtx ≠ Pubkey.zero) (sPost : SvmState)
      (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () sPost)
      (hCommit : c' = commitTx c metas signers sPost)
      (hBasket : PortfolioInactiveZeroPnl before →
        MatcherBasketEquityRule c metas ix (matcherRespAt sPost (txDataPtr c metas signers 5))
          (byteArrayRead ix 1).toNat 0 (PortfolioSnap.ofAcct before) (PortfolioSnap.ofAcct after)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after

/-- Exact step-indexed value delta parameterized directly by a concrete `OwnerScopedStep`. -/
def OwnerScopedStepDelta {w : TypedWorld} {ownerKey pKey : Pubkey} {c c' : AccountDb}
    {sg : List Pubkey} (step : OwnerScopedStep w ownerKey pKey c c' sg) (before after : ChainAcct) : Prop :=
  match step with
  | .tick _ _ => after = before
  | .externalTx _ _ _ => LamportCreditOnly before after
  | .targetTx metas sg ix _ _ _ _ => CoreStepDelta w c c' metas sg ix defaultCpiHandler pKey before after
  | .inboundCpi metas sg ix _ _ _ _ => CoreStepDelta w c c' metas sg ix defaultCpiHandler pKey before after
  | .matcherTx metas sg ix cpi _ _ _ _ _ _ _ => CoreStepDelta w c c' metas sg ix cpi pKey before after

/-- Step-indexed trace attaching a concrete `OwnerScopedStepDelta` to every step of `OwnerScopedHistory`. -/
inductive OwnerScopedValueTrace (w : TypedWorld) (ownerKey pKey : Pubkey) :
    ∀ {c0 cN : AccountDb}, OwnerScopedHistory w ownerKey pKey c0 cN → ChainAcct → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : OwnerScopedValueTrace w ownerKey pKey (.refl c) a a
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {hist : OwnerScopedHistory w ownerKey pKey c0 c1}
      {st : OwnerScopedStep w ownerKey pKey c1 c2 sg} {a0 a1 a2 : ChainAcct}
      (hPrev : OwnerScopedValueTrace w ownerKey pKey hist a0 a1)
      (hLk1 : c1.accts pKey = some a1) (hLk2 : c2.accts pKey = some a2)
      (hDelta : OwnerScopedStepDelta st a1 a2) : OwnerScopedValueTrace w ownerKey pKey (.step hist st) a0 a2

theorem equity_eq_of_data_eq {before after : ChainAcct} (hData : after.data = before.data) :
    portfolioEquity after = portfolioEquity before ∧ ∀ j < 8, legEquity after j = legEquity before j := by
  rcases before with ⟨_, _, _, _, _⟩
  rcases after with ⟨_, _, _, _, _⟩
  dsimp only at hData
  subst hData
  exact ⟨rfl, fun _ _ => rfl⟩

theorem clean_of_data_eq {before after : ChainAcct} (hData : after.data = before.data) :
    PortfolioInactiveZeroPnl before → PortfolioInactiveZeroPnl after := by
  rcases before with ⟨_, _, _, _, _⟩
  rcases after with ⟨_, _, _, _, _⟩
  dsimp only at hData
  subst hData
  exact id
end

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepDelta."
end Percolator.Verify.AbstractOpenStepDelta
