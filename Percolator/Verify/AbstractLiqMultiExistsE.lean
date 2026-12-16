import Percolator.Verify.AbstractLiqMultiExistsD

namespace Percolator.Verify.AbstractLiqMultiExistsE

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
  AbstractLiqForwardHelpers AbstractLiqMultiExistsA
  AbstractLiqMultiExistsC AbstractLiqMultiExistsD
/-- Generalized Mode 0 loss settlement (`settleAndRefreshLeg`) allowing arbitrary `L.posPnl`,
`H.capital`, `L.lockedMm`, and `M.buffer` (requiring only `L.posPnl + H.capital + L.lockedMm < loss`
so `shortfall > 0`). Only leg `i`'s isolated firewall is debited, sibling legs are untouched. -/
theorem multiLeg_settleAndRefreshLeg_loss_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : kSideOf L M < L.entryK) (ha : M.status = STATUS_ACTIVE) (fits : SyncFits L M H)
    (hshort : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < legLossNat L M)
    (hTotPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat) (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCapD : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat) (hBufD : M.buffer.toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDIns : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDRes : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) :
    ∃ sf t nM nI,
      settleAndRefreshLeg d m p i curSlot true s = .ok sf t ∧ 0 < sf.toNat ∧
      sf.toNat = legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) ∧
      let chg := minU sf M.buffer
      let capDeb := H.capital + L.lockedMm
      let toWd := decide (M.buffer.toNat ≤ sf.toNat)
      Ctx s0 t d m p (legPtrAt p i) (lossDex D M chg capDeb) (lossMkt M L.posPnl chg capDeb toWd)
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI, lockedMm := 0,
                 lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧
      StackStep s t 56 ∧ nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps := by
  have f := pf.leg hi
  obtain ⟨loss, s1, hLossRun, hLossVal, hLossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  replace hLossVal : loss.toNat = legLossNat L M := hLossVal.trans (ite_eq_left hk).symm
  have c1 := c.stackOnly f hLossStep.2.1
  have room1 : StackRoom s1 48 := hLossStep.1.room_after (room.mono (by omega))
  have hltPnl : L.posPnl < loss := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hrem1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltPnl)
  have hltCap : H.capital < loss - L.posPnl := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hrem2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltCap)
  have hltLock : L.lockedMm < loss - L.posPnl - H.capital := UInt64.lt_iff_toNat_lt.mpr (by omega)
  let sf := loss - L.posPnl - H.capital - L.lockedMm
  have hsfNat : sf.toNat = _ := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltLock)
  have hsfPosNat : 0 < sf.toNat := by omega
  have hsfNe : (sf == 0) = false := beq_eq_false_iff_ne.mpr fun h => Nat.ne_of_gt hsfPosNat (congrArg UInt64.toNat h)
  obtain ⟨s2, hBurnRun, hsp2, c2⟩ : ∃ s2,
      (if L.posPnl > 0 then (Market.sub_totalPosPnl m L.posPnl Err.arithmeticOverflow >>= fun _ => pure ())
       else pure ()) s1 = .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl } H L := by
    by_cases hp : L.posPnl > 0
    · obtain ⟨_, s2, hsub, hsp, c2⟩ := ctx_mkt_sub f c1 Market.totalPosPnlOff (by decide) (by decide)
        L.posPnl (fld := Market.totalPosPnl) (fun _ => rfl) hTotPnl
        fun _ _ hk => c1.rm ▸ ra5 (Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk)
      exact ⟨s2, (congrFun (ite_eq_left hp) s1).trans (bind_step hsub rfl), hsp, c2⟩
    · exact ⟨s1, by simp [hp], rfl, by simpa only [u64_eq_zero_of_not_pos hp, UInt64.sub_zero] using c1⟩
  obtain ⟨s3, hFreeRun, hsp3, c3⟩ : ∃ s3,
      (if H.capital > 0 then PortfolioHeader.set_capital p (H.capital - H.capital) else pure ()) s2 = .ok () s3 ∧
      s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0 } L := by
    by_cases hc : H.capital > 0
    · obtain ⟨s3, hset, hsp, c3⟩ := ctx_set_PortfolioHeader_capital f c2 0
      exact ⟨s3, by simpa only [hc, UInt64.sub_self, ↓reduceIte] using hset, hsp, c3⟩
    · exact ⟨s2, by simp [hc], rfl, c2.cc rfl rfl (by rw [← u64_eq_zero_of_not_pos hc]) rfl⟩
  obtain ⟨s4, hLockRun, hsp4, c4⟩ : ∃ s4,
      (if L.lockedMm > 0 then (do
        Leg.set_lockedMm (legPtrAt p i) (L.lockedMm - L.lockedMm)
        let _ ← PortfolioHeader.sub_totalLockedMm p L.lockedMm
        pure ()) else pure ()) s3 = .ok () s4 ∧ s4.stackSp = s3.stackSp ∧
      Ctx s0 s4 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm } { L with lockedMm := 0 } := by
    by_cases hl : L.lockedMm > 0
    · obtain ⟨s3a, hsetL, hsp3a, c3a⟩ := ctx_set_Leg_lockedMm f c3 0
      obtain ⟨_, s4, hsubL, hsp4, c4⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c3a L.lockedMm hLock
      exact ⟨s4, (congrFun (ite_eq_left hl) s3).trans (bind_step (UInt64.sub_self _ ▸ hsetL) (bind_step hsubL rfl)),
        hsp4.trans hsp3a, c4⟩
    · have hlZ := u64_eq_zero_of_not_pos hl
      exact ⟨s3, by simp [hl], rfl, c3.cc rfl rfl (by simp [hlZ]) (by rw [← hlZ])⟩
  let chg := minU sf M.buffer
  have hchgLe : chg.toNat ≤ sf.toNat ∧ chg.toNat ≤ M.buffer.toNat :=
    ⟨minU_toNat sf M.buffer ▸ Nat.min_le_left .., minU_toNat sf M.buffer ▸ Nat.min_le_right ..⟩
  have hfit : ∀ x : UInt64, x.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 →
      x.toNat + chg.toNat < 2 ^ 64 := fun _ _ => by omega
  let D1 := { D with totalBuffer := D.totalBuffer - chg }
  let M1 := { M with totalPosPnl := M.totalPosPnl - L.posPnl, buffer := M.buffer - chg,
                     cumBadDebtPaid := if chg > 0 then M.cumBadDebtPaid + chg else M.cumBadDebtPaid }
  let D2 := creditDex D1 M1 chg
  let M2 := creditMkt M1 chg
  let H4 := { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm }
  let L4 := { L with lockedMm := 0 }
  obtain ⟨s5, hBufRun, hsp5, c5⟩ : ∃ s5, writeOffShortfall d m sf true s4 = .ok sf s5 ∧
      s5.stackSp = s4.stackSp ∧ Ctx s0 s5 d m p (legPtrAt p i) D2 M2 H4 L4 := by
    by_cases hcp : chg > 0
    · obtain ⟨_, s4a, h4a, hsp4a, c4a⟩ := ctx_mkt_sub f c4 Market.bufferOff (by decide) (by decide)
        chg (fld := Market.buffer) (fun _ => rfl) hchgLe.2
        fun _ _ hk => c4.rm ▸ ra5 (Market.read_after_sub_buffer _ _ _ _ _ _ f.vm hk)
      obtain ⟨_, s4b, h4b, hsp4b, c4b⟩ := ctx_dex_sub f c4a Dex.totalBufferOff (by decide) (by decide)
        chg (fld := Dex.totalBuffer) (fun _ => rfl) (Nat.le_trans hchgLe.2 hBufD)
        fun _ _ hk => c4a.rd ▸ ra5 (Dex.read_after_sub_totalBuffer _ _ _ _ _ _ f.vd hk)
      obtain ⟨rd4c, w4c⟩ := Market.read_after_set_cumBadDebtPaid m (M.cumBadDebtPaid + chg) s4b _ f.vm rfl
      have c4c' : Ctx s0 _ d m p (legPtrAt p i) D1 M1 H4 L4 :=
        (c4b.wM f (by decide) (by decide) (c4b.rm ▸ rd4c) w4c).cc rfl (by simp [M1, hcp]) rfl rfl
      obtain ⟨s5, hcr, hsp5, c5⟩ := creditMarketFromLoser_exists f c4c' chg
        (hfit _ hIns) (hfit _ hDIns) (hfit _ hReal) (hfit _ hDRes)
      refine ⟨s5, ?_, by rw [hsp5, writeU64_stackSp, hsp4b, hsp4a], c5⟩
      simp only [writeOffShortfall, hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer c4.rm) ?_
      simp only [show (if sf < M.buffer then sf else M.buffer) = chg from rfl, hcp, ↓reduceIte]
      exact bind_step h4a (bind_step h4b (bind_step (fieldRun Market.cumBadDebtPaid c4b.rm)
        (bind_step (rfl : Market.set_cumBadDebtPaid m _ s4b = _) (bind_step hcr rfl))))
    · have hchgZ := u64_eq_zero_of_not_pos hcp
      refine ⟨s4, ?_, rfl, c4.cc (by simp [D2, D1, hchgZ, creditDex_zero])
        (by simp [M2, M1, hchgZ, creditMkt_zero]) rfl rfl⟩
      simp only [writeOffShortfall, hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer c4.rm) ?_
      simp only [show (if sf < M.buffer then sf else M.buffer) = chg from rfl, hcp, ↓reduceIte]
      rfl
  let capDeb := H.capital + L.lockedMm
  have hcapDebNat : capDeb.toNat = H.capital.toNat + L.lockedMm.toNat :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt hCapD D.totalCapital.toNat_lt)
  let D3 := creditDex { D2 with totalCapital := D2.totalCapital - capDeb } M2 capDeb
  let M3 := creditMkt M2 capDeb
  obtain ⟨s6, hCapRun, hsp6, c6⟩ : ∃ s6,
      (if capDeb > 0 then (do
        let _ ← Dex.sub_totalCapital d capDeb
        creditMarketFromLoser d m capDeb) else pure ()) s5 = .ok () s6 ∧
      s6.stackSp = s5.stackSp ∧ Ctx s0 s6 d m p (legPtrAt p i) D3 M3 H4 L4 := by
    have hrepayLe : (if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat :=
      Nat.le_trans (Nat.le_of_eq (minU_toNat chg M1.insFronted)) (Nat.min_le_left ..)
    have htoRLe : (chg - if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepayLe)]
      omega
    have hfit2 : ∀ x b : UInt64, b.toNat ≤ chg.toNat → x.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat <
        2 ^ 64 → (x + b).toNat + capDeb.toNat < 2 ^ 64 := fun _ _ hb _ =>
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (u64_add_le_of_le hb (by omega)) _) (by omega)
    by_cases hcd : capDeb > 0
    · obtain ⟨_, s5a, h5a, hsp5a, c5a⟩ := ctx_dex_sub f c5 Dex.totalCapitalOff (by decide) (by decide)
        capDeb (fld := Dex.totalCapital) (fun _ => rfl) (hcapDebNat ▸ hCapD)
        fun _ _ hk => c5.rd ▸ ra5 (Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk)
      obtain ⟨s6, h6, hsp6, c6⟩ := creditMarketFromLoser_exists f c5a capDeb
        (hfit2 _ _ hrepayLe hIns) (hfit2 _ _ hrepayLe hDIns) (hfit2 _ _ htoRLe hReal) (hfit2 _ _ htoRLe hDRes)
      exact ⟨s6, (congrFun (ite_eq_left hcd) s5).trans (bind_step h5a h6), hsp6.trans hsp5a, c6⟩
    · have hcdZ := u64_eq_zero_of_not_pos hcd
      exact ⟨s5, by simp [hcd], rfl,
        c5.cc (by simp [D3, hcdZ, creditDex_zero]) (by simp [M3, hcdZ, creditMkt_zero]) rfl rfl⟩
  let toWd := decide (M.buffer.toNat ≤ sf.toNat)
  have hBufZero : (M3.buffer == 0) = toWd := by
    rw [show M3.buffer = M.buffer - chg by simp [M3, M2, M1, creditMkt]]
    by_cases hle : M.buffer.toNat ≤ sf.toNat
    · have hchgE : chg = M.buffer := ite_eq_right (UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr hle))
      simp [toWd, hle, hchgE]
    · have hlt : sf < M.buffer := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hchgE : chg = sf := ite_eq_left hlt
      have hnz : M.buffer - sf ≠ 0 := mt (congrArg UInt64.toNat) (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt), UInt64.toNat_zero]
        omega)
      simp [toWd, hle, hchgE, hnz]
  have hSt3 : M3.status = STATUS_ACTIVE := by simpa [M3, M2, M1, creditMkt] using ha
  let M4 := if toWd then { M3 with status := STATUS_WINDDOWN } else M3
  obtain ⟨s7, hWdRun, hsp7, c7⟩ : ∃ s7,
      (if (M3.status == STATUS_ACTIVE && M3.buffer == 0) = true then Market.set_status m STATUS_WINDDOWN
       else pure ()) s6 = .ok () s7 ∧ s7.stackSp = s6.stackSp ∧ Ctx s0 s7 d m p (legPtrAt p i) D3 M4 H4 L4 := by
    by_cases hwd : toWd = true
    · obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_status f c6 STATUS_WINDDOWN
      exact ⟨s7, by simpa only [hSt3, beq_self_eq_true, Bool.true_and, hBufZero, hwd, ↓reduceIte] using h7,
        hsp7, c7.cc rfl (by simp [M4, hwd]) rfl rfl⟩
    · exact ⟨s6, by simp [hSt3, hBufZero, Bool.eq_false_iff.mpr hwd], rfl, c6.cc rfl (by simp [M4, hwd]) rfl rfl⟩
  obtain ⟨s8, hEkRun, hsp8, c8⟩ := ctx_set_Leg_entryK f c7 (kSideOf L M)
  obtain ⟨s9, hPpRun, hsp9, c9⟩ := ctx_set_Leg_posPnl f c8 0
  have room9 : StackRoom s9 40 :=
    (room1.mono (by omega)).of_sp_eq (by rw [hsp9, hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2])
  let L9 := { L4 with entryK := kSideOf L M, posPnl := 0 }
  obtain ⟨-, -, -, hMark, hSlot, -, hImBps, hMmBps, -, hMinMm, hOiL, hOiS, hRawL, hRawS, -, -, -, -⟩ :=
    lossMkt_margin_fields M L.posPnl chg capDeb toWd
  have ⟨_, hnew9, fits9⟩ := syncFits_transfer (L' := L9) (M' := M4) (H' := H4) fits rfl rfl
    hMark hMinMm hMmBps hImBps hOiL hOiS hRawL hRawS fits.2.2.2.2.2.1 fits.2.2.2.2.2.2.1 (Nat.zero_le _)
    (by simpa only [H4, UInt64.toNat_zero, Nat.zero_add] using (H.totalLockedMm - L.lockedMm).toNat_lt)
  obtain ⟨t, hSyncRun⟩ := sync_act_pub pf hi curSlot c9 room9 hs hr fits9
  obtain ⟨nM, nI, hnM, hnI, cSync, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s9 t c9.rd c9.rm c9.rh c9.rl room9 hSyncRun
  have hlockZ : ∀ nm tlm : UInt64, lockRebal 0 nm 0 tlm = (0, 0, tlm) := fun nm tlm => by
    by_cases hgt : nm > 0
    all_goals simp [lockRebal, minU, hgt]
  have hkSide : loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
      .ok (TypedGeneralLiveness.kSideOf L M) s := by
    simpa only [TypedGeneralLiveness.kSideOf] using TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff
      Market.kShortOff M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  have hRunFull : settleAndRefreshLeg d m p i curSlot true s = .ok sf t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
    refine bind_step hkSide (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [ite_eq_right (by simpa [UInt64.lt_iff_toNat_lt] using Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp hk)),
      ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using hk)]
    refine bind_step hLossRun ?_
    have hSfl : settleFirewallLoss d m p (legPtrAt p i) L.posPnl loss true s1 = .ok (0, sf) s6 := by
      unfold settleFirewallLoss
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltPnl)), UInt64.sub_self]
      refine ite_act_k hBurnRun (bind_step (fieldRun PortfolioHeader.capital c2.rh) ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltCap))]
      refine ite_unit_k hFreeRun (bind_step (fieldRun Leg.lockedMm c3.rl) ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltLock))]
      simpa only [bind_assoc, pure_bind] using ite_unit_k hLockRun
        (bind_step hBufRun (by simpa only [bind_assoc] using ite_unit_k hCapRun (k := pure ((0 : UInt64), sf)) rfl))
    refine bind_step hSfl ?_
    dsimp only
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hsfPosNat : (0 : UInt64) < sf)]
    exact bind_step (fieldRun Market.status c6.rm) (bind_step (fieldRun Market.buffer c6.rm)
      (ite_unit_k hWdRun (bind_step hEkRun (bind_step (rfl : realizeWinnerPnl d m p 0 s8 = .ok 0 s8)
        (bind_step hPpRun (bind_step hSyncRun rfl))))))
  exact ⟨sf, t, nM, nI, hRunFull, hsfPosNat, by omega, (c9.trans cSync).cc rfl rfl (by simp [H4, L4, hlockZ])
      (by simp [L4, H4, hlockZ, show M4.lastOracleSlot = M.lastOracleSlot from hSlot]),
    ((AbstractTradeWire1.settle_idk pf hi curSlot true).run (fun _ => room) hRunFull).1,
    hnM.trans (hMmBps ▸ hnew9 M.mmBps), hnI.trans (hImBps ▸ hnew9 M.imBps)⟩

end Percolator.Verify.AbstractLiqMultiExistsE

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsE."
