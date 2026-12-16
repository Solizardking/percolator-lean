import Percolator.Verify.AbstractLiqMultiCoverA
namespace Percolator.Verify.AbstractLiqMultiCoverB
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqMultiExistsA
  AbstractLiqMultiCoverA
/-- Saturating gain multiplication always succeeds (stack-only success). -/
theorem coverMulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧ StackStep s s' 8 ∧
      MemStackOr s s' (fun _ => False) := by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  obtain ⟨q, t, run, _, _, step, mem, -⟩ := mulDiv64_succeeds_full a b d s hd
    (mulHi_lt (UInt64.not_le.mp ‹_›)) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩
private theorem legLossNat_lt (L : Leg) (M : Market) : legLossNat L M < 2 ^ 64 := by
  unfold legLossNat
  split
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
  · omega
theorem coverLossU_toNat (L : Leg) (M : Market) : (coverLossU L M).toNat = legLossNat L M := by
  simp only [coverLossU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (legLossNat_lt L M)]
theorem coverSettleTail {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot tp1 pp : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D { M with totalPosPnl := tp1 } H L)
    (room : StackRoom s 40) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSt : M.status = STATUS_ACTIVE) (hF : SyncFits L M H) (hpp : pp = coverPosMid L M)
    (hTotLe : tp1.toNat ≤ M.realizedPool.toNat) (hPpTot : (coverPosMid L M).toNat ≤ tp1.toNat)
    (hPpPool : (coverPosMid L M).toNat ≤ M.realizedPool.toNat)
    (hSub : tp1 - coverPosMid L M = M.totalPosPnl - L.posPnl) (hRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64) :
    ∃ (t : SvmState) (nM nI : UInt64), coverFinK d m p i curSlot (kSideOf L M) pp s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) (coverD1 D L M) (coverM1 M L) (coverH1 H L M)
        (coverL1 H L M curSlot) ∧
      StackStep s t 40 ∧ LockFacts L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm := by
  subst hpp
  obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ := coverFinK_exists pf hi curSlot (kSideOf L M)
    (coverPosMid L M) c room hSt hs hr hF hTotLe hPpTot hPpPool hRes hCapFit hDCapFit
  obtain rfl : nM = UInt64.ofNat (newMarginNat L M M.mmBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
  obtain rfl : nI = UInt64.ofNat (newMarginNat L M M.imBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
  exact ⟨t, _, _, hTail, hnM, hnI, cFin.cc rfl (congrArg (fun x =>
    { M with totalPosPnl := x, realizedPool := M.realizedPool - coverPosMid L M }) hSub) rfl rfl, stTail, hLF⟩
theorem settleFirewallLoss_absorbed {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (lossV : UInt64)
    (hLePos : lossV.toNat ≤ L.posPnl.toNat) (hLeTot : lossV.toNat ≤ M.totalPosPnl.toNat) :
    ∃ s', Percolator.Core.Kernels.settleFirewallLoss d m p lp L.posPnl lossV false s =
        .ok (L.posPnl - lossV, 0) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := M.totalPosPnl - lossV } H L := by
  have hpb : minU lossV L.posPnl = lossV := UInt64.toNat_inj.mp ((minU_toNat _ _).trans (Nat.min_eq_left hLePos))
  have h := Percolator.Verify.AbstractWindDownLosingLeg.settleFirewallLoss_exists f c lossV false
  simp only [hpb, UInt64.sub_self, AbstractLiqMultiCoverA.minU_zero_left, UInt64.add_zero, UInt64.sub_zero,
    Percolator.Verify.AbstractWindDownLosingLeg.waterfallD, Percolator.Verify.AbstractWindDownLosingLeg.creditedD,
    Percolator.Verify.AbstractWindDownLosingLeg.waterfallM, Percolator.Verify.AbstractWindDownLosingLeg.creditedM] at h
  obtain ⟨s', hSfl, sp', c'⟩ := h (fun h => absurd rfl h) hLeTot (Nat.zero_le _) (by decide) (Nat.zero_le _)
    (Nat.zero_le _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _)
  exact ⟨s', hSfl, sp', c'.cc rfl rfl rfl rfl⟩
theorem settle_open_head {d m p : Ptr} {i curSlot : UInt64} {s0 s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : (if kSideOf L M > L.entryK then do
          let rawGain ← mulDiv64Sat L.rawBasis (kSideOf L M - L.entryK) (POS_SCALE * K_SCALE)
          let posPnl ← creditSatGain m L.posPnl rawGain
          coverFinK d m p i curSlot (kSideOf L M) posPnl
        else if L.entryK > kSideOf L M then do
          let loss ← mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE)
          let (pp', sf') ← settleFirewallLoss d m p (legPtrAt p i) L.posPnl loss false
          if sf' > 0 then
            if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
              Market.set_status m STATUS_WINDDOWN
          let _ ← coverFinK d m p i curSlot (kSideOf L M) pp'
          return sf'
        else coverFinK d m p i curSlot (kSideOf L M) L.posPnl) s = .ok 0 t) :
    settleAndRefreshLeg d m p i curSlot false s = .ok 0 t := by
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩)
    (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩)
    (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_))
  rw [ite_eq_left hact]
  refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff
    Market.kShortOff M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm))
    (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_)
  rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
  by_cases hg : L.entryK < kSideOf L M
  all_goals by_cases hl : kSideOf L M < L.entryK
  all_goals simpa only [hg, hl, ↓reduceIte, bind_assoc, coverFinK, pure_bind] using hk
theorem sub_sub_sub_cancel (a b c : Nat) (h1 : c ≤ b) (h2 : b ≤ a) : (a - c) - (b - c) = a - b := by omega
end Percolator.Verify.AbstractLiqMultiCoverB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverB."
