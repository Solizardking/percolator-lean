import Percolator.Verify.AbstractOp23LpGrowWitnessAmm

/-!
Shared parametric layer of the Issue #157 concrete witnesses A and B (`mode = 4`, taker closes, LP opens
from flat or grows same-side): the post-trade margin-gate helpers for the LP and the taker, and the
slot-0 corollary of `gRunMode4Entry` with the outcome normalised to the fixture slot and market key.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowWitnessAB

open LeanSVM LeanSVM.Verify
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMultiFresh (LockedPortfolio)
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23LpGrowModel
open Percolator.Verify.AbstractOp23LpGrowPreHyps (lpGrowHoMode)
open Percolator.Verify.AbstractOp23LpGrowHyps Percolator.Verify.AbstractOp23LpGrowDispatch
open Percolator.Verify.AbstractOp23LpGrowWitnessFixture
open Percolator.Verify.AbstractOp23LpGrowWitnessCommon
open Percolator.Verify.AbstractOp23LpGrowWitnessLock
open Percolator.Verify.AbstractOp23LpGrowWitnessStep
open Percolator.Verify.AbstractOp23LpGrowWitnessAmm

instance (H : PortfolioHeader) (L : Leg) (M : Market) : Decidable (gMkt1LiveProp H L M) :=
  inferInstanceAs (Decidable (_ ∧ _))

section
variable {s0 : SvmState} {off : MatcherOffer} {px fq : UInt64}
  {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
  (B : gPrefixBundle s0 off px fq M0 HT HL LT LL) {t : SvmState} {Hpost : PortfolioHeader} {Lpost : Leg}
  (hBel : Below (gStateCoreOf s0 off px fq) t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
include B hBel

theorem gGateLp {Mpost : Market} (hH : PortfolioHeader.read t gLpDataV = Hpost)
    (hL : Leg.read t (legPtrAt gLpDataV 0) = Lpost) (hM : Market.read t gMkt1DataV = Mpost)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read t (legPtrAt gLpDataV j) = Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gLpDataV j))
    (hNum : Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      gMkt1LiveProp Hpost Lpost Mpost) :
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio gLpDataV gFreshCtxV (gStateCoreOf s0 off px fq).slot t :=
  have hSpLe : (gStateCoreOf s0 off px fq).stackSp.toNat ≤ gArgsBufV.toNat := B.spK.symm ▸ Nat.le_refl _
  ⟨hNum.1, hNum.2.1, B.slotK.symm ▸ gLocked_lp_slot0 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
    (Nat.le_trans hBel.2 hSpLe) hH hL hM
    (fun j hj hne => (congrArg Leg.active (hOth j hj hne)).trans (B.inLp j hj hne)) hNum.2.2⟩

theorem gGateTk (hH : PortfolioHeader.read t gTakerDataV = Hpost)
    (hL : Leg.read t (legPtrAt gTakerDataV 0) = Lpost)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read t (legPtrAt gTakerDataV j) = Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV j))
    (hNum : Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      Lpost.side = SIDE_FLAT ∧ SyncFits gSibVal gMkt2Val Hpost) :
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio gTakerDataV gFreshCtxV (gStateCoreOf s0 off px fq).slot t :=
  have hSpLe : (gStateCoreOf s0 off px fq).stackSp.toNat ≤ gArgsBufV.toNat := B.spK.symm ▸ Nat.le_refl _
  ⟨hNum.1, hNum.2.1, B.slotK.symm ▸ gLocked_taker_sib1 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
    (Nat.le_trans hBel.2 hSpLe) hH (Or.inr (hL ▸ hNum.2.2.1))
    ((hOth 1 (by decide) (by decide)).trans B.reads.2.2.2.2.2.1)
    (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (B.inTk j hj h0 h1)) hNum.2.2.2⟩

end

/-- `gRunMode4Entry` specialised to a taker leg in slot 0, with the outcome read at the fixture slot
    and market key, plus the quote reads and the sibling leg. -/
theorem gRunWitnessAB {kind : LpStartKind} {takerIsLong : UInt8}
    {s0 : SvmState} {maxQty limitPrice px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0 (gMode4Off takerIsLong maxQty limitPrice) px fq M0 HT HL LT LL)
    (hAmm : gAmmEntryProp s0 px fq)
    (hQOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ maxQty.toNat ∧ offerLimitOk px limitPrice 4 takerIsLong)
    (H : LpGrowCoreHyps 1040 kind (lpGrowHoMode takerIsLong)
      gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf s0 (gMode4Off takerIsLong maxQty limitPrice) px fq))
    (hS : H.mktKey = gMkt1KeyV ∧ H.slotSell = 0) :
    ∃ sPost : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) ∧
      handleTradeWithMatcher ACC_MEM_LO s0 = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, sPost) ∧
      (gStateCOf s0).readU64 (gMcDataV + AmmOff.quotesBase) = px ∧
      (gStateCOf s0).readU64 (gMcDataV + AmmOff.quotesBase + 8) = fq ∧
      LpGrowTradeOutcome kind gDDataV gMkt1DataV gTakerDataV gLpDataV gMktKey
        (lpGrowHoMode takerIsLong) H.qty H.execPrice 100
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      Leg.read sPost (legPtrAt gTakerDataV 1) = Leg.read s0 (legPtrAt gTakerDataV 1) := by
  obtain ⟨sPost, hE, hHnd, hDisp, hEnt, hOut, hTk⟩ := gRunMode4Entry B hAmm hQOk H
  rw [B.slotK, hS.1, B.env.2.2.2.2.2.2.2.1] at hOut
  exact ⟨sPost, hE, hHnd, hDisp, hEnt, B.quotes.1, B.quotes.2, hOut,
    (hTk 1 (by decide) (hS.2 ▸ by decide)).trans (B.reads.2.2.2.2.2.1.trans B.reads.2.2.2.2.2.2.1.symm)⟩

end Percolator.Verify.AbstractOp23LpGrowWitnessAB

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowWitnessAB."
