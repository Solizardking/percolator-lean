import Percolator.Verify.AbstractOp23SettledRealize

/-!
General constructive forward existence for `Core.Kernels.settleAndRefreshLeg ... false` on ANY
open leg (`side ≠ SIDE_FLAT`, `rawBasis > 0`), ANY `entryK` (gain `kSide > entryK`, loss
`entryK > kSide`, or neutral `kSide = entryK`), ANY `posPnl ≥ 0`, and ANY market status
(`STATUS_ACTIVE` or `STATUS_WINDDOWN`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledRefresh

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedGeneralLiveness (kSideOf winRawGain winGain SyncFits)
open Percolator.Verify.AbstractLiqForwardHelpers (mulDiv64CeilSat_exists)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledCtx
open Percolator.Verify.AbstractOp23SettledRealize

private theorem settle_finish {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader}
    {L L1 : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D1 M1 H1 L1) (room : StackRoom s 48)
    (hD : D1 = settleMidD D M H L) (hM : M1 = settleMidM M H L) (hH : H1 = settleMidH H L M)
    (hL : { L1 with entryK := kSideOf L M } = settleMidL L M H)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hFit : SettleFits D M H L) :
    ∃ t, (do
        Leg.set_entryK (legPtrAt p i) (kSideOf L M)
        let posPnl ← realizeWinnerPnl d m p (settleMidPnl L M)
        Leg.set_posPnl (legPtrAt p i) posPnl
        syncLegMargins m p i curSlot
        return (0 : UInt64)) s = .ok 0 t ∧
      StackStep s t 48 ∧
      Ctx s0 t d m p (legPtrAt p i) (settleFullD D M H L) (settleFullM M H L)
        (settleFullH M H L) (settleFullL M H L curSlot) := by
  have f := pf.leg hi
  obtain ⟨s1, hEk, sp1, c1⟩ := AbstractWindDownTrace.ctx_set_Leg_entryK f c (kSideOf L M)
  have room1 : StackRoom s1 48 := room.of_sp_eq sp1
  obtain ⟨s2, hReal, stReal, c2⟩ := realizeWinnerPnl_general_exists f (c1.cc hD hM hH hL) (settleMidPnl L M)
    (room1.mono (by omega)) hFit.2.1
  obtain ⟨s3, hPnl, sp3, c3⟩ :=
    ctx_set_leg_pnl f c2 (realizeRemPnl (settleMidM M H L) (settleMidPnl L M))
  obtain ⟨t, nM, nI, hSync, hnM, hnI, cFin, stSync, -⟩ :=
    syncLegMargins_act_exists pf hi curSlot c3 ((stReal.room_after room1).of_sp_eq sp3) hs hr hFit.2.2
  obtain rfl : nM = UInt64.ofNat _ := UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
  obtain rfl : nI = UInt64.ofNat _ := UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
  exact ⟨t, bind_step hEk (bind_step hReal (bind_step hPnl (bind_step hSync rfl))),
    StackStep.of_sp_eq_left sp1 (StackStep.trans (StackStep.of_sp stReal sp3) stSync), cFin⟩

/-- General constructive `settleAndRefreshLeg ... false` for ANY open leg (`entryK` arbitrary,
    `posPnl ≥ 0`, `STATUS_ACTIVE` or `STATUS_WINDDOWN`). -/
theorem settleAndRefreshLeg_general_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hFit : SettleFits D M H L) :
    ∃ t, settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧ StackStep s t 56 ∧
      Ctx s0 t d m p (legPtrAt p i) (settleFullD D M H L) (settleFullM M H L)
        (settleFullH M H L) (settleFullL M H L curSlot) := by
  have f := pf.leg hi
  suffices h : ExecAuto.ExecOk (settleAndRefreshLeg d m p i curSlot false) s (fun r t => r = 0 ∧ StackStep s t 56 ∧
      Ctx s0 t d m p (legPtrAt p i) (settleFullD D M H L) (settleFullM M H L) (settleFullH M H L)
        (settleFullL M H L curSlot)) by
    obtain ⟨_, t, run, rfl, st, ct⟩ := h
    exact ⟨t, run, st, ct⟩
  unfold settleAndRefreshLeg
  refine .bind_of_eq (fieldRun Leg.side c.rl) (.bind_of_eq (fieldRun Leg.rawBasis c.rl)
    (.bind_of_eq (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (show (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine .bind_of_eq (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
    M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm))
    (.bind_of_eq (fieldRun Leg.entryK c.rl) ?_)
  rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
  by_cases hL : L.entryK > kSideOf L M
  · have hG : ¬ kSideOf L M > L.entryK := UInt64.not_lt.mpr (UInt64.le_of_lt hL)
    obtain ⟨hSf0, hPbLe, hLdLe, hCapFit, hCapLe, hIns, hTIns, hPool, hRes⟩ := hFit.1 hL
    obtain ⟨lossV, sA, hCeil, hLossVal, stA⟩ :=
      mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s
        (by decide) (room.mono (by omega))
    obtain rfl : lossV = settleLossOf L M := by
      rw [settleLossOf, ite_eq_left hL, lossOf, ← hLossVal, UInt64.ofNat_toNat]
    dsimp only [settleSfOf, settleLdOf, settleFdOf, settlePbOf] at hSf0
    have hSfl := settleFirewallLoss_exists f (c.stackOnly f stA.2.1) (settleLossOf L M) false
    simp only [hSf0, minU_zero_left, UInt64.toNat_zero, Nat.add_zero] at hSfl
    obtain ⟨sB, hSfl, spB, cB⟩ := hSfl (fun h => absurd rfl h) hPbLe hLdLe hCapFit hCapLe (Nat.zero_le _)
      hIns hTIns hPool hRes
    obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot cB ((stA.1.room_after room).of_sp_eq spB)
      (ite_eq_left hL).symm ((ite_eq_right hG).trans (ite_eq_left hL)).symm rfl rfl hs hr hFit
    rw [ite_eq_right hG, ite_eq_left hL]
    refine .bind_of_eq hCeil (.bind_of_eq hSfl ?_)
    dsimp only
    rw [ite_eq_right (by decide)]
    exact ⟨0, t, by simpa only [settleMidPnl, hG, ↓reduceIte, settlePbOf] using hFin, rfl,
      StackStep.trans (StackStep.of_sp stA.1 spB) stFin, cFin⟩
  have hLoss0 : settleLossOf L M = 0 := by simp [settleLossOf, hL]
  have hP0 : settlePbOf L M = 0 := by simp [settlePbOf, hLoss0, minU_zero_left]
  have hF0 : settleFdOf L M H = 0 := by simp [settleFdOf, hLoss0, hP0, minU_zero_left]
  have hL0 : settleLdOf L M H = 0 := by simp [settleLdOf, hLoss0, hP0, hF0, minU_zero_left]
  by_cases hG : kSideOf L M > L.entryK
  · obtain ⟨rg, sA, hRg, stA, mA⟩ := mulDiv64Sat_ok_clean L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    have hRgVal := (mulDiv64Sat_spec (by decide) (room.mono (by omega)) hRg).1
    have cA := c.stackOnly f mA
    obtain ⟨pn, sB, hCs⟩ : ∃ r t, creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hCs
    have hWinEq : satAddGain rg L.posPnl M.totalPosPnl = settleGainOf L M := by
      rw [settleGainOf, winGain, ite_eq_left hG, winRawGain, ← hRgVal, UInt64.ofNat_toNat]
    obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot (cA.trans cB)
      ((stA.room_after room).of_sp_eq spB) (by simp [settleMidD, hL]) (by simp [settleMidM, hG, hWinEq])
      (by simp [settleMidH, hF0, hL0]) (by simp [settleMidL, hL0]) hs hr hFit
    rw [ite_eq_left hG]
    refine .bind_of_eq hRg (.bind_of_eq hCs ?_)
    exact ⟨0, t, by simpa only [settleMidPnl, hG, ↓reduceIte, hWinEq] using hFin, rfl,
      StackStep.trans (StackStep.of_sp stA spB) stFin, cFin⟩
  · obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot c (room.mono (by omega))
      (by simp [settleMidD, hL]) (by simp [settleMidM, hG, hL])
      (by simp [settleMidH, hF0, hL0]) (by simp [settleMidL, hL0]) hs hr hFit
    rw [ite_eq_right hG, ite_eq_right hL]
    exact ⟨0, t, by simpa only [settleMidPnl, hG, ↓reduceIte, hP0, UInt64.sub_zero] using hFin, rfl,
      stFin.mono (by omega), cFin⟩

end Percolator.Verify.AbstractOp23SettledRefresh

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledRefresh."
