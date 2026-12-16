import Percolator.Verify.TypedOp23SettledRealize

/-!
General constructive forward existence for `Core.Kernels.settleAndRefreshLeg ... false` on ANY
open leg (`side ≠ SIDE_FLAT`, `rawBasis > 0`), ANY `entryK` (gain `kSide > entryK`, loss
`entryK > kSide`, or neutral `kSide = entryK`), ANY `posPnl ≥ 0`, and ANY market status
(`STATUS_ACTIVE` or `STATUS_WINDDOWN`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledRefresh

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedGeneralLiveness (kSideOf winRawGain winGain SyncFits)
open Percolator.Verify.TypedLiqForwardHelpers (mulDiv64CeilSat_exists)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledCtx
open Percolator.Verify.TypedOp23SettledRealize

private theorem mulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hdPos : 0 < d.toNat)
    (room : StackRoom s 8) :
    ∃ q t, mulDiv64Sat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  have hd : d ≠ 0 := fun e => by
    subst e
    simp at hdPos
  by_cases hHi : mulHi64 a b ≥ d
  · have hRun : mulDiv64Sat a b d s = .ok 0xFFFFFFFFFFFFFFFF s := by
      unfold mulDiv64Sat
      simp [hHi]
    exact ⟨0xFFFFFFFFFFFFFFFF, s, hRun, (mulDiv64Sat_spec hdPos room hRun).1,
      StackStep.refl _ _, MemStackOr.refl _ _⟩
  · obtain ⟨q, t, run, -, -, step, mem, -⟩ :=
      mulDiv64_succeeds_full a b d s hd (mulHi_lt (UInt64.not_le.mp hHi)) room
    have hRun : mulDiv64Sat a b d s = .ok q t := by
      unfold mulDiv64Sat
      simp only [hHi, ↓reduceIte]
      exact run
    exact ⟨q, t, hRun, (mulDiv64Sat_spec hdPos room hRun).1, step,
      fun x hx => mem x fun h => hx (Or.inl h)⟩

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
  obtain ⟨s1, hEk, sp1, c1⟩ := ctx_set_leg_ek f c (kSideOf L M)
  have c1' : Ctx s0 s1 d m p (legPtrAt p i) (settleMidD D M H L) (settleMidM M H L)
      (settleMidH H L M) (settleMidL L M H) := c1.cc hD hM hH hL
  have room1 : StackRoom s1 48 := room.of_sp_eq sp1
  obtain ⟨s2, hReal, stReal, c2⟩ :=
    realizeWinnerPnl_general_exists f c1' (settleMidPnl L M) (room1.mono (by omega)) hFit.2.1
  obtain ⟨s3, hPnl, sp3, c3⟩ :=
    ctx_set_leg_pnl f c2 (realizeRemPnl (settleMidM M H L) (settleMidPnl L M))
  have room3 : StackRoom s3 40 := (stReal.room_after room1).of_sp_eq sp3
  obtain ⟨t, nM, nI, hSync, hnM, hnI, cFin, stSync, -⟩ :=
    syncLegMargins_act_exists pf hi curSlot c3 room3 hs hr hFit.2.2
  have hNmW : nM = UInt64.ofNat (newMarginNat
      { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
      (settleFullM M H L) (settleFullM M H L).mmBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
  have hNiW : nI = UInt64.ofNat (newMarginNat
      { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
      (settleFullM M H L) (settleFullM M H L).imBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
  have hStep : StackStep s t 48 := by
    have a1 := stReal.1
    have b1 := stReal.2
    have a2 := stSync.1
    have b2 := stSync.2
    have hsp1 : s1.stackSp = s.stackSp := sp1
    have hsp3 : s3.stackSp = s2.stackSp := sp3
    rw [hsp1] at a1 b1
    rw [hsp3] at a2 b2
    exact ⟨by omega, by omega⟩
  refine ⟨t, bind_step hEk (bind_step hReal (bind_step hPnl (bind_step hSync rfl))), hStep, ?_⟩
  exact cFin.cc rfl rfl (by
      rw [hNmW, hNiW]
      rfl)
    (by
      rw [hNmW, hNiW]
      rfl)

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
  have hAct : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have hLoadK := TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
    M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  by_cases hG : kSideOf L M > L.entryK
  · have hNotL : ¬ (L.entryK > kSideOf L M) := UInt64.not_lt.mpr (UInt64.le_of_lt hG)
    have hLoss0 : settleLossOf L M = 0 := by simp [settleLossOf, hNotL]
    have hP0 : settlePbOf L M = 0 := by simp [settlePbOf, hLoss0, minU_zero_left]
    have hF0 : settleFdOf L M H = 0 := by simp [settleFdOf, hLoss0, hP0, minU_zero_left]
    have hL0 : settleLdOf L M H = 0 := by simp [settleLdOf, hLoss0, hP0, hF0, minU_zero_left]
    obtain ⟨rg, sA, hRg, hRgVal, stA, mA⟩ := mulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    have cA := c.stackOnly f mA
    obtain ⟨pn, sB, hCs⟩ : ∃ r t, creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hCs
    have hWinEq : satAddGain rg L.posPnl M.totalPosPnl = settleGainOf L M := by
      rw [settleGainOf, winGain, ite_eq_left hG, winRawGain, ← hRgVal, UInt64.ofNat_toNat]
    have hRoomB : StackRoom sB 48 := (stA.room_after room).of_sp_eq spB
    obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot (cA.trans cB) hRoomB
      (by simp [settleMidD, hNotL]) (by simp [settleMidM, hG, hWinEq])
      (by simp [settleMidH, hF0, hL0]) (by simp [settleMidL, hL0]) hs hr hFit
    have hStep : StackStep s t 56 := by
      have a1 := stA.1
      have b1 := stA.2
      have a2 := stFin.1
      have b2 := stFin.2
      rw [spB] at a2 b2
      exact ⟨by omega, by omega⟩
    refine ⟨t, ?_, hStep, cFin⟩
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left hAct]
    refine bind_step hLoadK (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
    rw [ite_eq_left hG]
    refine bind_step hRg (bind_step hCs ?_)
    simpa only [settleMidPnl, hG, ↓reduceIte, hWinEq] using hFin
  · by_cases hL : L.entryK > kSideOf L M
    · obtain ⟨hSf0, hPbLe, hLdLe, hCapFit, hCapLe, hIns, hTIns, hPool, hRes⟩ := hFit.1 hL
      obtain ⟨lossV, sA, hCeil, hLossVal, stA⟩ :=
        mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s
          (by decide) (room.mono (by omega))
      have hLossEq : lossV = settleLossOf L M := by
        rw [settleLossOf, ite_eq_left hL, lossOf, ← hLossVal, UInt64.ofNat_toNat]
      have cA := c.stackOnly f stA.2.1
      have hSfEq : ((lossV - minU lossV L.posPnl) - minU (lossV - minU lossV L.posPnl) H.capital) -
          minU ((lossV - minU lossV L.posPnl) - minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm = 0 := by
        simpa only [settleSfOf, settlePbOf, settleFdOf, settleLdOf, hLossEq] using hSf0
      have hBuf0 : minU (((lossV - minU lossV L.posPnl) - minU (lossV - minU lossV L.posPnl) H.capital) -
          minU ((lossV - minU lossV L.posPnl) - minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm)
          M.buffer = 0 := by
        rw [hSfEq, minU_zero_left]
      obtain ⟨sB, hSfl, spB, cB⟩ := settleFirewallLoss_exists f cA lossV false
        (fun hne => absurd hSfEq hne)
        (by simpa only [settlePbOf, hLossEq] using hPbLe)
        (by simpa only [settleLdOf, settleFdOf, settlePbOf, hLossEq] using hLdLe)
        (by simpa only [settleFdOf, settleLdOf, settlePbOf, hLossEq] using hCapFit)
        (by simpa only [settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq] using hCapLe)
        (by rw [hBuf0]
            exact Nat.zero_le _)
        (by rw [hBuf0]
            simpa only [settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq,
              UInt64.toNat_zero, Nat.add_zero] using hIns)
        (by rw [hBuf0]
            simpa only [settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq,
              UInt64.toNat_zero, Nat.add_zero] using hTIns)
        (by rw [hBuf0]
            simpa only [settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq,
              UInt64.toNat_zero, Nat.add_zero] using hPool)
        (by rw [hBuf0]
            simpa only [settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq,
              UInt64.toNat_zero, Nat.add_zero] using hRes)
      have hRoomB : StackRoom sB 48 := (stA.1.room_after room).of_sp_eq spB
      obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot cB hRoomB
        (by rw [hBuf0]
            simp only [settleMidD, hL, ↓reduceIte, settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq])
        (by rw [hBuf0]
            simp only [settleMidM, hG, hL, ↓reduceIte, settleCapDebOf, settleFdOf, settleLdOf, settlePbOf, hLossEq])
        (by simp only [settleMidH, settleFdOf, settleLdOf, settlePbOf, hLossEq])
        (by simp only [settleMidL, settleLdOf, settleFdOf, settlePbOf, hLossEq]) hs hr hFit
      have hStep : StackStep s t 56 := by
        have a1 := stA.1.1
        have b1 := stA.1.2
        have a2 := stFin.1
        have b2 := stFin.2
        rw [spB] at a2 b2
        exact ⟨by omega, by omega⟩
      refine ⟨t, ?_, hStep, cFin⟩
      unfold settleAndRefreshLeg
      refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
        (bind_step (fieldRun Leg.posPnl c.rl) ?_))
      rw [ite_eq_left hAct]
      refine bind_step hLoadK (bind_step (fieldRun Leg.entryK c.rl) ?_)
      rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
      rw [ite_eq_right hG, ite_eq_left hL]
      refine bind_step hCeil (bind_step hSfl ?_)
      dsimp only
      rw [hSfEq]
      simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
      simpa only [settleMidPnl, hG, ↓reduceIte, settlePbOf, hLossEq] using hFin
    · have hLoss0 : settleLossOf L M = 0 := by simp [settleLossOf, hL]
      have hP0 : settlePbOf L M = 0 := by simp [settlePbOf, hLoss0, minU_zero_left]
      have hF0 : settleFdOf L M H = 0 := by simp [settleFdOf, hLoss0, hP0, minU_zero_left]
      have hL0 : settleLdOf L M H = 0 := by simp [settleLdOf, hLoss0, hP0, hF0, minU_zero_left]
      obtain ⟨t, hFin, stFin, cFin⟩ := settle_finish pf hi curSlot c (room.mono (by omega))
        (by simp [settleMidD, hL]) (by simp [settleMidM, hG, hL])
        (by simp [settleMidH, hF0, hL0]) (by simp [settleMidL, hL0]) hs hr hFit
      refine ⟨t, ?_, stFin.mono (by omega), cFin⟩
      unfold settleAndRefreshLeg
      refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
        (bind_step (fieldRun Leg.posPnl c.rl) ?_))
      rw [ite_eq_left hAct]
      refine bind_step hLoadK (bind_step (fieldRun Leg.entryK c.rl) ?_)
      rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
      rw [ite_eq_right hG, ite_eq_right hL]
      simpa only [settleMidPnl, hG, ↓reduceIte, hP0, UInt64.sub_zero] using hFin

end Percolator.Verify.TypedOp23SettledRefresh

#print axioms Percolator.Verify.TypedOp23SettledRefresh.settleAndRefreshLeg_general_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledRefresh."
