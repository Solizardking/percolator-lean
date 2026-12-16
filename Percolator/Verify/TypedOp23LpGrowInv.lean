import Percolator.Verify.TypedOp23LpGrowHyps

/-!
Pure market & leg field invariants across `lpSettleM`, `debitedMkt`, `hoFeeMkt`, `hoUpdateEwmaM`,
and `hoCreditedMkt` for `tradeCore` hand-off modes (`mode = 2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowInv

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownLosingLeg Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.TypedOp23LpGrowModel

private theorem realizeM_inv (M : Market) (pp : UInt64) :
    SettleMktInv (realizeM M pp) M ∧ (realizeM M pp).tradeFeeBps = M.tradeFeeBps := by
  unfold realizeM
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · split
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨.refl _, rfl⟩

theorem lpSettleM_inv (kind : LpStartKind) (M1 : Market) (H : PortfolioHeader) (L : Leg) :
    SettleMktInv (lpSettleM kind M1 H L) M1 := by
  cases kind with
  | sameSide => exact settleFullM_inv M1 H L
  | flat => exact (realizeM_inv M1 L.posPnl).1
  | unalloc => exact (realizeM_inv M1 L.posPnl).1

theorem debitedMkt_inv (M : Market) (L : Leg) (red : UInt64) :
    (debitedMkt M L red).oiLong = M.oiLong ∧ (debitedMkt M L red).oiShort = M.oiShort ∧
    (debitedMkt M L red).rawBasisLong = M.rawBasisLong ∧
    (debitedMkt M L red).rawBasisShort = M.rawBasisShort ∧
    (debitedMkt M L red).adlLong = M.adlLong ∧ (debitedMkt M L red).adlShort = M.adlShort ∧
    (debitedMkt M L red).markPrice = M.markPrice ∧ (debitedMkt M L red).imBps = M.imBps ∧
    (debitedMkt M L red).mmBps = M.mmBps ∧ (debitedMkt M L red).minMm = M.minMm ∧
    (debitedMkt M L red).kLong = M.kLong ∧ (debitedMkt M L red).kShort = M.kShort ∧
    (debitedMkt M L red).tradeFeeBps = M.tradeFeeBps ∧
    (debitedMkt M L red).lastOracleSlot = M.lastOracleSlot := by
  unfold debitedMkt
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hoUpdateEwmaM_inv (M : Market) (qty px markP oiRef : UInt64) :
    let M' := hoUpdateEwmaM M qty px markP oiRef
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧ M'.rawBasisLong = M.rawBasisLong ∧
    M'.rawBasisShort = M.rawBasisShort ∧ M'.adlLong = M.adlLong ∧ M'.adlShort = M.adlShort ∧
    M'.markPrice = M.markPrice ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.lastOracleSlot = M.lastOracleSlot := by
  unfold hoUpdateEwmaM
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hoFeeMkt_inv (M3 : Market) (fee qty px markP oiSide : UInt64) :
    let M5 := hoFeeMkt M3 fee qty px markP oiSide
    M5.oiLong = M3.oiLong ∧ M5.oiShort = M3.oiShort ∧ M5.rawBasisLong = M3.rawBasisLong ∧
    M5.rawBasisShort = M3.rawBasisShort ∧ M5.adlLong = M3.adlLong ∧ M5.adlShort = M3.adlShort ∧
    M5.markPrice = M3.markPrice ∧ M5.imBps = M3.imBps ∧ M5.mmBps = M3.mmBps ∧
    M5.kLong = M3.kLong ∧ M5.kShort = M3.kShort ∧ M5.lastOracleSlot = M3.lastOracleSlot := by
  unfold hoFeeMkt
  split
  · exact hoUpdateEwmaM_inv { M3 with rewardAccrued := M3.rewardAccrued + fee } qty px markP oiSide
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hoPostMkt_oi_inv (kind : LpStartKind) (M : Market) (HS HB : PortfolioHeader)
    (LS LB : Leg) (mk : Pubkey) (mode : UInt8) (qty px : UInt64) :
    let M6 := hoPostMkt kind M HS HB LS LB mk mode qty px
    M6.oiLong = M.oiLong ∧ M6.oiShort = M.oiShort ∧ M6.rawBasisLong = M.rawBasisLong ∧
    M6.rawBasisShort = M.rawBasisShort ∧ M6.adlLong = M.adlLong ∧ M6.adlShort = M.adlShort ∧
    M6.markPrice = M.markPrice := by
  have h1 := settleFullM_inv M HS LS
  have h2 := (lpSettleM_inv kind (settleFullM M HS LS) HB
    (lpAfterAlloc kind LB M.marketId mk)).trans h1
  have h3 := debitedMkt_inv (lpSettleM kind (settleFullM M HS LS) HB
    (lpAfterAlloc kind LB M.marketId mk)) (settleFullL M HS LS 0) (hoRawXfer M LS mode qty)
  have h5 := hoFeeMkt_inv (hoPostMktMid kind M HS HB LS LB mk mode qty)
    (hoFeeVal qty M.markPrice M.tradeFeeBps) qty px M.markPrice (hoOiSide M mode)
  have hPre : let M5 := hoPostMktPreCred kind M HS HB LS LB mk mode qty px
      M5.oiLong = M.oiLong ∧ M5.oiShort = M.oiShort ∧ M5.rawBasisLong = M.rawBasisLong ∧
      M5.rawBasisShort = M.rawBasisShort ∧ M5.adlLong = M.adlLong ∧ M5.adlShort = M.adlShort ∧
      M5.markPrice = M.markPrice :=
    ⟨h5.1.trans (h3.1.trans h2.oiL), h5.2.1.trans (h3.2.1.trans h2.oiS),
     h5.2.2.1.trans (h3.2.2.1.trans h2.rawL), h5.2.2.2.1.trans (h3.2.2.2.1.trans h2.rawS),
     h5.2.2.2.2.1.trans (h3.2.2.2.2.1.trans h2.adlL),
     h5.2.2.2.2.2.1.trans (h3.2.2.2.2.2.1.trans h2.adlS),
     h5.2.2.2.2.2.2.1.trans (h3.2.2.2.2.2.2.1.trans h2.mark)⟩
  cases kind with
  | unalloc => exact hPre
  | flat => exact hPre
  | sameSide => exact hPre

theorem settleFullM_tradeFee (M : Market) (H : PortfolioHeader) (L : Leg) :
    (settleFullM M H L).tradeFeeBps = M.tradeFeeBps := by
  have h1 : (settleMidM M H L).tradeFeeBps = M.tradeFeeBps := by
    unfold settleMidM
    split
    · rfl
    · split
      · unfold waterfallM creditedM
        rfl
      · rfl
  exact (realizeM_inv (settleMidM M H L) (settleMidPnl L M)).2.trans h1

theorem lpSettleM_tradeFee (kind : LpStartKind) (M1 : Market) (H : PortfolioHeader) (L : Leg) :
    (lpSettleM kind M1 H L).tradeFeeBps = M1.tradeFeeBps := by
  cases kind with
  | sameSide => exact settleFullM_tradeFee M1 H L
  | flat => exact (realizeM_inv M1 L.posPnl).2
  | unalloc => exact (realizeM_inv M1 L.posPnl).2

theorem lpSettleL_fields (kind : LpStartKind) (M1 : Market) (H : PortfolioHeader) (L : Leg)
    (curSlot : UInt64) :
    (lpSettleL kind M1 H L curSlot).active = L.active ∧
    (lpSettleL kind M1 H L curSlot).side = L.side ∧
    (lpSettleL kind M1 H L curSlot).rawBasis = L.rawBasis := by
  cases kind with
  | sameSide => exact ⟨rfl, rfl, rfl⟩
  | flat => exact ⟨rfl, rfl, rfl⟩
  | unalloc => exact ⟨rfl, rfl, rfl⟩

end Percolator.Verify.TypedOp23LpGrowInv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowInv."
