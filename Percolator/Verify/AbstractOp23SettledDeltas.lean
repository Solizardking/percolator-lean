import Percolator.Verify.AbstractOp23SettledMath

/-!
Exact capital, `lockedMm`, `posPnl`, exec-price spread, and total-equity (`capital + totalLockedMm + posPnl`)
accounting delta identities for BOTH Long (`pL`) and Short (`pS`) portfolios across Op 23 reducing closes
(0 trade fee, arbitrary unsettled gains/losses `entryK ≠ kSide`, arbitrary `posPnl ≥ 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledDeltas

open Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedGeneralLiveness (kSideOf winRawGain winGain SyncFits)
open Percolator.Verify.AbstractOp23SettledMath

def spreadRecvLong (qty execPrice markPrice : UInt64) : Nat :=
  if execPrice ≠ 0 ∧ execPrice > markPrice then execSpreadNat qty.toNat execPrice.toNat markPrice.toNat else 0
def spreadPayLong (qty execPrice markPrice : UInt64) : Nat :=
  if execPrice ≠ 0 ∧ execPrice < markPrice then execSpreadNat qty.toNat execPrice.toNat markPrice.toNat else 0
def spreadRecvShort (qty execPrice markPrice : UInt64) : Nat := spreadPayLong qty execPrice markPrice
def spreadPayShort (qty execPrice markPrice : UInt64) : Nat := spreadRecvLong qty execPrice markPrice

theorem lockRebal_exact (oldLock newMm cap totLock : UInt64)
    (hle : oldLock.toNat ≤ totLock.toNat) (hcap : cap.toNat + totLock.toNat < 2 ^ 64) :
    let r := lockRebal oldLock newMm cap totLock
    r.2.1.toNat + r.1.toNat = cap.toNat + oldLock.toNat ∧
    r.2.1.toNat + r.2.2.toNat = cap.toNat + totLock.toNat := by
  unfold lockRebal minU
  grind

theorem satAddGain_no_wrap (rg pp tp : UInt64) : pp.toNat + (satAddGain rg pp tp).toNat < 2 ^ 64 := by
  unfold satAddGain
  grind

theorem realize_cap_and_pnl (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64)
    (hFit : RealizeFits D M H pp) :
    (realizeH H M pp).capital.toNat = H.capital.toNat + (realizePaid M pp).toNat ∧
    (realizeH H M pp).totalLockedMm = H.totalLockedMm ∧
    (realizePaid M pp).toNat + (realizeRemPnl M pp).toNat = pp.toNat := by
  unfold RealizeFits realizeFromFront at hFit
  unfold realizeH realizePaid realizeRemPnl realizeFromFront
  grind

/-- Loss-waterfall and gain-credit bookkeeping of the pre-realization (`settleMid*`) stage. -/
private theorem settleMid_sums (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (hFit : SettleFits D M H L) :
    (settleMidPnl L M).toNat + (settlePbOf L M).toNat = L.posPnl.toNat + (settleGainOf L M).toNat ∧
    (settlePbOf L M).toNat + (settleFdOf L M H).toNat + (settleLdOf L M H).toNat = (settleLossOf L M).toNat ∧
    (settleFdOf L M H).toNat ≤ H.capital.toNat ∧ (settleLdOf L M H).toNat ≤ L.lockedMm.toNat ∧
    (settleLdOf L M H).toNat ≤ H.totalLockedMm.toNat := by
  have hNw := satAddGain_no_wrap (winRawGain L M) L.posPnl M.totalPosPnl
  have hLoss := hFit.1
  unfold settleSfOf at hLoss
  unfold settleMidPnl settleLdOf settleFdOf settlePbOf settleGainOf winGain settleLossOf minU at *
  grind

theorem settleFull_exact_deltas (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (curSlot : UInt64) (hFit : SettleFits D M H L) :
    let H1 := settleFullH M H L
    let L1 := settleFullL M H L curSlot
    let paid := realizePaid (settleMidM M H L) (settleMidPnl L M)
    L1.posPnl = realizeRemPnl (settleMidM M H L) (settleMidPnl L M) ∧
    H1.capital.toNat + L1.lockedMm.toNat + (settleFdOf L M H).toNat + (settleLdOf L M H).toNat =
      H.capital.toNat + L.lockedMm.toNat + paid.toNat ∧
    H1.capital.toNat + H1.totalLockedMm.toNat + L1.posPnl.toNat + (settleLossOf L M).toNat =
      H.capital.toNat + H.totalLockedMm.toNat + L.posPnl.toNat + (settleGainOf L M).toNat := by
  obtain ⟨hRCap, hRLock, hRPnl⟩ := realize_cap_and_pnl _ _ _ _ hFit.2.1
  obtain ⟨hMidEq, hLossSum, hFdLe, hLdLeL, hLdLeTot⟩ := settleMid_sums D M H L hFit
  have hReb : (settleFullH M H L).capital.toNat + (settleFullL M H L curSlot).lockedMm.toNat =
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).capital.toNat +
        (settleMidL L M H).lockedMm.toNat ∧
      (settleFullH M H L).capital.toNat + (settleFullH M H L).totalLockedMm.toNat =
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).capital.toNat +
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).totalLockedMm.toNat :=
    lockRebal_exact _ _ _ _ hFit.2.2.2.2.2.2.2.2.2.1 hFit.2.2.2.2.2.2.2.2.2.2
  rw [hRCap, hRLock] at hReb
  dsimp only [settleMidH, settleMidL] at hReb
  rw [u64_sub_toNat hFdLe, u64_sub_toNat hLdLeL, u64_sub_toNat hLdLeTot] at hReb
  refine ⟨rfl, by omega, ?_⟩
  rw [show (settleFullL M H L curSlot).posPnl = realizeRemPnl (settleMidM M H L) (settleMidPnl L M) from rfl]
  omega

theorem applySpread_cap_eq (H : PortfolioHeader) (qty execPrice markPrice : UInt64)
    (isLong : Bool) (hBnd : execSpreadNat qty.toNat execPrice.toNat markPrice.toNat < 2 ^ 64)
    (hRecv : execPrice ≠ 0 → (if isLong then execPrice > markPrice else execPrice < markPrice) →
      H.capital.toNat + execSpreadNat qty.toNat execPrice.toNat markPrice.toNat < 2 ^ 64)
    (hPay : execPrice ≠ 0 → (if isLong then execPrice < markPrice else execPrice > markPrice) →
      execSpreadNat qty.toNat execPrice.toNat markPrice.toNat ≤ H.capital.toNat) :
    let H' := if isLong then applySpreadToLongHdr H qty execPrice markPrice
              else applySpreadToShortHdr H qty execPrice markPrice
    let pay := if isLong then spreadPayLong qty execPrice markPrice
               else spreadPayShort qty execPrice markPrice
    let recv := if isLong then spreadRecvLong qty execPrice markPrice
                else spreadRecvShort qty execPrice markPrice
    H'.capital.toNat + pay = H.capital.toNat + recv ∧ H'.totalLockedMm = H.totalLockedMm := by
  have hSpr : (UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat markPrice.toNat)).toNat =
      execSpreadNat qty.toNat execPrice.toNat markPrice.toNat := Nat.mod_eq_of_lt hBnd
  unfold applySpreadToLongHdr applySpreadToShortHdr spreadPayShort spreadRecvShort spreadPayLong spreadRecvLong
  generalize execSpreadNat qty.toNat execPrice.toNat markPrice.toNat = e at *
  generalize UInt64.ofNat e = u at *
  grind

theorem postCloseLeg_lockedMm (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market) (red curSlot : UInt64) :
    (postCloseLeg H1 L1 M3 red curSlot).lockedMm = (reducedLegAdl H1 L1 M3 red curSlot).lockedMm := by
  unfold postCloseLeg
  split
  · rename_i h
    simp [reducedLegAdl, debitedLeg, h.2.1.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT, zeroLeg,
      lockRebal]
    grind
  · rfl

theorem postSide_exact_deltas (D : Dex) (M M3 : Market) (H : PortfolioHeader) (L : Leg)
    (red qty execPrice curSlot : UInt64) (isLong : Bool) (hSet : SettleFits D M H L)
    (hRedFit : SyncFits (debitedLeg (settleFullL M H L curSlot) red) M3 (settleFullH M H L))
    (hSprBnd : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hRecv : execPrice ≠ 0 → (if isLong then execPrice > M.markPrice else execPrice < M.markPrice) →
      (reducedHdrAdl (settleFullH M H L) (settleFullL M H L curSlot) M3 red).capital.toNat +
        execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPay : execPrice ≠ 0 → (if isLong then execPrice < M.markPrice else execPrice > M.markPrice) →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
        (reducedHdrAdl (settleFullH M H L) (settleFullL M H L curSlot) M3 red).capital.toNat) :
    let HBase := reducedHdrAdl (settleFullH M H L) (settleFullL M H L curSlot) M3 red
    let HPost := if isLong then applySpreadToLongHdr HBase qty execPrice M.markPrice
                 else applySpreadToShortHdr HBase qty execPrice M.markPrice
    let LPost := postCloseLeg (settleFullH M H L) (settleFullL M H L curSlot) M3 red curSlot
    let pay := if isLong then spreadPayLong qty execPrice M.markPrice
               else spreadPayShort qty execPrice M.markPrice
    let recv := if isLong then spreadRecvLong qty execPrice M.markPrice
                else spreadRecvShort qty execPrice M.markPrice
    LPost.posPnl = realizeRemPnl (settleMidM M H L) (settleMidPnl L M) ∧
    HPost.capital.toNat + LPost.lockedMm.toNat +
      (settleFdOf L M H).toNat + (settleLdOf L M H).toNat + pay =
      H.capital.toNat + L.lockedMm.toNat +
      (realizePaid (settleMidM M H L) (settleMidPnl L M)).toNat + recv ∧
    HPost.capital.toNat + HPost.totalLockedMm.toNat + LPost.posPnl.toNat +
      (settleLossOf L M).toNat + pay =
      H.capital.toNat + H.totalLockedMm.toNat + L.posPnl.toNat +
      (settleGainOf L M).toNat + recv := by
  obtain ⟨hPnl, hCapS, hEqS⟩ := settleFull_exact_deltas D M H L curSlot hSet
  have hDebLk : (debitedLeg (settleFullL M H L curSlot) red).lockedMm =
      (settleFullL M H L curSlot).lockedMm := by
    unfold debitedLeg
    split
    all_goals rfl
  have hReb := lockRebal_exact (settleFullL M H L curSlot).lockedMm
    (UInt64.ofNat (newMarginNat (debitedLeg (settleFullL M H L curSlot) red) M3 M3.mmBps))
    (settleFullH M H L).capital (settleFullH M H L).totalLockedMm
    (hDebLk ▸ hRedFit.2.2.2.2.2.2.2.1) hRedFit.2.2.2.2.2.2.2.2
  have hSpr := applySpread_cap_eq _ qty execPrice M.markPrice isLong hSprBnd hRecv hPay
  have hPnlPost := postCloseLeg_posPnl (settleFullH M H L) (settleFullL M H L curSlot) M3 red curSlot
  have hLkPost := postCloseLeg_lockedMm (settleFullH M H L) (settleFullL M H L curSlot) M3 red curSlot
  refine ⟨hPnlPost.trans hPnl, ?_, ?_⟩
  · rw [hLkPost]
    dsimp only [reducedHdrAdl, reducedLegAdl] at hSpr ⊢
    omega
  · rw [hPnlPost, hSpr.2]
    dsimp only [reducedHdrAdl] at hSpr ⊢
    omega

end Percolator.Verify.AbstractOp23SettledDeltas

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledDeltas."
