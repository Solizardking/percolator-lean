import Percolator.Verify.TypedOp23SettledMath

/-!
Exact capital, `lockedMm`, `posPnl`, exec-price spread, and total-equity (`capital + totalLockedMm + posPnl`)
accounting delta identities for BOTH Long (`pL`) and Short (`pS`) portfolios across Op 23 reducing closes
(0 trade fee, arbitrary unsettled gains/losses `entryK ≠ kSide`, arbitrary `posPnl ≥ 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledDeltas

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedGeneralLiveness (kSideOf winRawGain winGain SyncFits)
open Percolator.Verify.TypedOp23SettledMath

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
  unfold lockRebal
  by_cases hA : oldLock > newMm
  · simp only [hA, ↓reduceIte]
    have hlt := UInt64.lt_iff_toNat_lt.mp hA
    have hSub1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    have hAdd := u64_add_toNat (show cap.toNat + (oldLock - newMm).toNat < 2 ^ 64 by omega)
    have hSub2 := u64_sub_toNat (show (oldLock - newMm).toNat ≤ totLock.toNat by omega)
    rw [hAdd, hSub2, hSub1]
    omega
  · simp only [hA, ↓reduceIte]
    by_cases hB : newMm > oldLock
    · simp only [hB, ↓reduceIte]
      have hTuLe : (minU (newMm - oldLock) cap).toNat ≤ cap.toNat :=
        (minU_toNat _ _).symm ▸ Nat.min_le_right _ _
      by_cases hT : minU (newMm - oldLock) cap > 0
      · simp only [hT, ↓reduceIte]
        have hSubC := u64_sub_toNat hTuLe
        have hAddL := u64_add_toNat (show oldLock.toNat + (minU (newMm - oldLock) cap).toNat < 2 ^ 64 by omega)
        have hAddT := u64_add_toNat (show totLock.toNat + (minU (newMm - oldLock) cap).toNat < 2 ^ 64 by omega)
        rw [hSubC, hAddL, hAddT]
        omega
      · simp [hT]
    · simp [hB]

theorem satAddGain_no_wrap (rg pp tp : UInt64) : pp.toNat + (satAddGain rg pp tp).toNat < 2 ^ 64 := by
  unfold satAddGain
  dsimp only
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hPpLt := pp.toNat_lt
  have hSubP : ((0xFFFFFFFFFFFFFFFF : UInt64) - pp).toNat = 2 ^ 64 - 1 - pp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMax]
  split
  all_goals
    try
      rename_i h1
      have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1)
    split
    · rename_i h2
      have := UInt64.lt_iff_toNat_lt.mp h2
      omega
    · omega

theorem realize_cap_and_pnl (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64)
    (hFit : RealizeFits D M H pp) :
    (realizeH H M pp).capital.toNat = H.capital.toNat + (realizePaid M pp).toNat ∧
    (realizeH H M pp).totalLockedMm = H.totalLockedMm ∧
    (realizePaid M pp).toNat + (realizeRemPnl M pp).toNat = pp.toNat := by
  unfold realizeH realizePaid realizeRemPnl
  by_cases hP : realizeFromPool M pp = true
  · simp only [hP, Bool.true_or, ↓reduceIte]
    exact ⟨u64_add_toNat (hFit.1 hP).2.2.2.1, trivial, by simp⟩
  · by_cases hF : realizeFromFront M pp = true
    · simp only [hF, Bool.or_true, ↓reduceIte]
      have hEnt : realizeEntersFront M pp = true := by
        unfold realizeFromFront at hF
        exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hF).1).1
      exact ⟨u64_add_toNat ((hFit.2 hEnt).2.1 hF).2.2.2.2.1, trivial, by simp⟩
    · have hPf : realizeFromPool M pp = false := Bool.eq_false_iff.mpr hP
      have hFf : realizeFromFront M pp = false := Bool.eq_false_iff.mpr hF
      simp only [hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, trivial, by simp⟩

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
  obtain ⟨hLossFit, hRealFit, hSyncFit⟩ := hFit
  have hReb := lockRebal_exact (settleMidL L M H).lockedMm
    (UInt64.ofNat (newMarginNat
      { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
      (settleFullM M H L) (settleFullM M H L).mmBps))
    (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).capital
    (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).totalLockedMm
    hSyncFit.2.2.2.2.2.2.2.1 hSyncFit.2.2.2.2.2.2.2.2
  obtain ⟨hRCap, hRLock, hRPnl⟩ := realize_cap_and_pnl _ _ _ _ hRealFit
  have hFdLe : (settleFdOf L M H).toNat ≤ H.capital.toNat := (minU_toNat _ _).symm ▸ Nat.min_le_right _ _
  have hLdLeL : (settleLdOf L M H).toNat ≤ L.lockedMm.toNat := (minU_toNat _ _).symm ▸ Nat.min_le_right _ _
  have hPbLeP : (settlePbOf L M).toNat ≤ L.posPnl.toNat := (minU_toNat _ _).symm ▸ Nat.min_le_right _ _
  have hPbLeLoss : (settlePbOf L M).toNat ≤ (settleLossOf L M).toNat := (minU_toNat _ _).symm ▸ Nat.min_le_left _ _
  have hLdLeTot : (settleLdOf L M H).toNat ≤ H.totalLockedMm.toNat := by
    by_cases hL : L.entryK > kSideOf L M
    · exact (hLossFit hL).2.2.1
    · have h0 : settleLossOf L M = 0 := by simp [settleLossOf, hL]
      have hld0 : settleLdOf L M H = 0 := by simp [settleLdOf, settleFdOf, settlePbOf, h0, minU_zero_left]
      rw [hld0]
      exact Nat.zero_le _
  have hSubCap := u64_sub_toNat hFdLe
  have hSubLL := u64_sub_toNat hLdLeL
  have hSubTot := u64_sub_toNat hLdLeTot
  have hMidEq : (settleMidPnl L M).toNat + (settlePbOf L M).toNat =
      L.posPnl.toNat + (settleGainOf L M).toNat := by
    unfold settleMidPnl
    by_cases hG : kSideOf L M > L.entryK
    · have hPb0 : settlePbOf L M = 0 := by
        simp [settlePbOf, settleLossOf, UInt64.not_lt.mpr (UInt64.le_of_lt hG), minU_zero_left]
      have hNw : L.posPnl.toNat + (settleGainOf L M).toNat < 2 ^ 64 := by
        simpa [settleGainOf, winGain, hG] using satAddGain_no_wrap (winRawGain L M) L.posPnl M.totalPosPnl
      simp [hG, hPb0, u64_add_toNat hNw]
    · have hG0 : settleGainOf L M = 0 := by simp [settleGainOf, winGain, hG]
      simp [hG, hG0, u64_sub_toNat hPbLeP, Nat.sub_add_cancel hPbLeP]
  have hLossSum : (settlePbOf L M).toNat + (settleFdOf L M H).toNat + (settleLdOf L M H).toNat =
      (settleLossOf L M).toNat := by
    by_cases hL : L.entryK > kSideOf L M
    · have hFdLe1 : (settleFdOf L M H).toNat ≤ (settleLossOf L M - settlePbOf L M).toNat :=
        (minU_toNat _ _).symm ▸ Nat.min_le_left _ _
      have hLdLe2 : (settleLdOf L M H).toNat ≤
          ((settleLossOf L M - settlePbOf L M) - settleFdOf L M H).toNat :=
        (minU_toNat _ _).symm ▸ Nat.min_le_left _ _
      have hS1 := u64_sub_toNat hPbLeLoss
      have hS2 := u64_sub_toNat hFdLe1
      have hS3 := u64_sub_toNat hLdLe2
      have hSfN : (settleSfOf L M H).toNat = 0 := congrArg UInt64.toNat (hLossFit hL).1
      unfold settleSfOf at hSfN
      omega
    · have h0 : settleLossOf L M = 0 := by simp [settleLossOf, hL]
      have hP0 : settlePbOf L M = 0 := by simp [settlePbOf, h0, minU_zero_left]
      have hF0 : settleFdOf L M H = 0 := by simp [settleFdOf, h0, hP0, minU_zero_left]
      have hL0 : settleLdOf L M H = 0 := by simp [settleLdOf, h0, hP0, hF0, minU_zero_left]
      simp [h0, hP0, hF0, hL0]
  refine ⟨rfl, ?_, ?_⟩
  · have h1 : (settleFullH M H L).capital.toNat + (settleFullL M H L curSlot).lockedMm.toNat =
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).capital.toNat +
        (settleMidL L M H).lockedMm.toNat := hReb.1
    rw [hRCap] at h1
    dsimp only [settleMidH, settleMidL] at h1
    rw [hSubCap, hSubLL] at h1
    omega
  · have h2 : (settleFullH M H L).capital.toNat + (settleFullH M H L).totalLockedMm.toNat =
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).capital.toNat +
        (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)).totalLockedMm.toNat := hReb.2
    rw [hRCap, hRLock] at h2
    dsimp only [settleMidH] at h2
    rw [hSubCap, hSubTot] at h2
    have hPnl : (settleFullL M H L curSlot).posPnl = realizeRemPnl (settleMidM M H L) (settleMidPnl L M) := rfl
    rw [hPnl]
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
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat markPrice.toNat)
  have hSprNat : spr.toNat = execSpreadNat qty.toNat execPrice.toNat markPrice.toNat := Nat.mod_eq_of_lt hBnd
  by_cases h0 : execPrice = 0 ∨ execPrice = markPrice
  · have hN1 : ¬ (execPrice ≠ 0 ∧ execPrice < markPrice) := fun ⟨a, b⟩ =>
      h0.elim a (fun e => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp b) (congrArg UInt64.toNat e))
    have hN2 : ¬ (execPrice ≠ 0 ∧ execPrice > markPrice) := fun ⟨a, b⟩ =>
      h0.elim a (fun e => Nat.ne_of_gt (UInt64.lt_iff_toNat_lt.mp b) (congrArg UInt64.toNat e))
    cases isLong
    all_goals simp [applySpreadToLongHdr, applySpreadToShortHdr, spreadPayLong, spreadRecvLong,
      spreadPayShort, spreadRecvShort, h0, hN1, hN2]
  · rcases not_or.mp h0 with ⟨hn0, hne⟩
    by_cases hgt : execPrice > markPrice
    · have hNotLt : ¬ execPrice < markPrice := UInt64.not_lt.mpr (UInt64.le_of_lt hgt)
      cases isLong
      · have hp := hPay hn0 hgt
        have hSub := u64_sub_toNat (show spr.toNat ≤ H.capital.toNat by omega)
        dsimp only [spr] at hSub hSprNat
        simp [applySpreadToShortHdr, spreadPayShort, spreadRecvShort, spreadPayLong, spreadRecvLong,
          hn0, hne, hgt, hNotLt]
        omega
      · have hr := hRecv hn0 hgt
        have hAdd := u64_add_toNat (show H.capital.toNat + spr.toNat < 2 ^ 64 by omega)
        dsimp only [spr] at hAdd hSprNat
        simp [applySpreadToLongHdr, spreadPayLong, spreadRecvLong, hn0, hne, hgt, hNotLt]
        omega
    · have hlt : execPrice < markPrice := UInt64.lt_iff_toNat_lt.mpr (by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt)
        have : execPrice.toNat ≠ markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        omega)
      cases isLong
      · have hr := hRecv hn0 hlt
        have hAdd := u64_add_toNat (show H.capital.toNat + spr.toNat < 2 ^ 64 by omega)
        dsimp only [spr] at hAdd hSprNat
        simp [applySpreadToShortHdr, spreadPayShort, spreadRecvShort, spreadPayLong, spreadRecvLong,
          hn0, hne, hgt, hlt]
        omega
      · have hp := hPay hn0 hlt
        have hSub := u64_sub_toNat (show spr.toNat ≤ H.capital.toNat by omega)
        dsimp only [spr] at hSub hSprNat
        simp [applySpreadToLongHdr, spreadPayLong, spreadRecvLong, hn0, hne, hgt, hlt]
        omega

theorem postCloseLeg_lockedMm (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market) (red curSlot : UInt64) :
    (postCloseLeg H1 L1 M3 red curSlot).lockedMm = (reducedLegAdl H1 L1 M3 red curSlot).lockedMm := by
  unfold postCloseLeg
  split
  · rename_i h
    have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg L1 red) M3 M3.mmBps) = 0 := by
      simp [debitedLeg, h.2.1.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
    have hLk0 : (lockRebal L1.lockedMm 0 H1.capital H1.totalLockedMm).1 = 0 := by
      unfold lockRebal
      by_cases hp : L1.lockedMm > 0
      · simp [hp]
      · simp [u64_eq_zero_of_not_pos hp]
    simp [reducedLegAdl, hNm0, hLk0, zeroLeg]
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

end Percolator.Verify.TypedOp23SettledDeltas

#print axioms Percolator.Verify.TypedOp23SettledDeltas.settleFull_exact_deltas
#print axioms Percolator.Verify.TypedOp23SettledDeltas.postSide_exact_deltas
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledDeltas."
