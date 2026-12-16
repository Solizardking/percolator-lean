import Percolator.Verify.AbstractWindDownLosingLegB

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Constructive `settleFirewallLoss` matching the exact waterfall (`waterfallD`, `waterfallM`). -/
theorem settleFirewallLoss_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (loss : UInt64) (allowBankrupt : Bool)
    (hab : ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm ≠ 0 →
      allowBankrupt = true)
    (hPbLe : (minU loss L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
      L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (_hCapDebFit : (minU (loss - minU loss L.posPnl) H.capital).toNat +
      (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat < 2 ^ 64)
    (hCapDebLe : (minU (loss - minU loss L.posPnl) H.capital +
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
        M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64) :
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := ((loss - pb) - fd) - ld
    let buf := minU sf M.buffer
    let capDeb := fd + ld
    ∃ s', Core.Kernels.settleFirewallLoss d m p lp L.posPnl loss allowBankrupt s =
        .ok (L.posPnl - pb, sf) s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  let sf := ((loss - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hBuf1 := minU_le_left_toNat buf M.insFronted
  have hBuf2 := sub_minU_le_left buf M.insFronted
  change M.insurance.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hIns
  change D.totalInsurance.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hTIns
  change M.realizedPool.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hPool
  change D.totalResidual.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hRes
  obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1, burnStep m pb s = .ok () s1 ∧ s1.stackSp = s.stackSp ∧
      Ctx s0 s1 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } H L := by
    by_cases hp : pb > 0
    · obtain ⟨_, s1, hA⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
        (off := Market.totalPosPnlOff) (delta := pb) (s := s)
        (show pb.toNat ≤ (Market.read s m).totalPosPnl.toNat from c.rm ▸ hPbLe)
      obtain ⟨rd, _, _, _, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hA
      exact ⟨s1, by
        simp only [burnStep, hp, ↓reduceIte]
        exact bind_step hA rfl, kSubU64At_sp hA, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩
    · exact ⟨s, by simp [burnStep, hp], rfl, c.cc rfl (by simp [u64_eq_zero_of_not_pos hp]) rfl rfl⟩
  obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2, freeStep p H.capital fd s1 = .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } { H with capital := H.capital - fd } L := by
    by_cases hp : fd > 0
    · obtain ⟨s2, hA, spA, cA⟩ := ctx_set_PortfolioHeader_capital f c1 (H.capital - fd)
      exact ⟨s2, by simpa only [freeStep, hp, ↓reduceIte] using hA, spA, cA⟩
    · exact ⟨s1, by simp [freeStep, hp], rfl, c1.cc rfl rfl (by simp [u64_eq_zero_of_not_pos hp]) rfl⟩
  obtain ⟨s3, h3, sp3, c3⟩ : ∃ s3, lockStep p lp L.lockedMm ld s2 = .ok () s3 ∧ s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb }
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : ld > 0
    · obtain ⟨sA, hA, spA, cA⟩ := ctx_set_Leg_lockedMm f c2 (L.lockedMm - ld)
      obtain ⟨_, sB, hB, spB, cB⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cA ld hLdLe
      exact ⟨sB, by
        simp only [lockStep, hp, ↓reduceIte]
        exact bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
    · have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s2, by simp [lockStep, hp], rfl, c2.cc rfl rfl (by simp [hz]) (by simp [hz])⟩
  obtain ⟨s4, h4, sp4, c4⟩ := writeOffShortfall_exists f c3 sf allowBankrupt hab hTBuf
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf1 M.insurance.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf1 D.totalInsurance.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf2 M.realizedPool.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf2 D.totalResidual.toNat) (by omega))
  let M2 := creditedM { M with totalPosPnl := M.totalPosPnl - pb, buffer := M.buffer - buf,
                               cumBadDebtPaid := M.cumBadDebtPaid + buf } buf
  obtain ⟨s5, h5, sp5, c5⟩ : ∃ s5, capStep d m capDeb s4 = .ok () s5 ∧ s5.stackSp = s4.stackSp ∧
      Ctx s0 s5 d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : capDeb > 0
    · obtain ⟨_, sA, hA⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
        (off := Dex.totalCapitalOff) (delta := capDeb) (s := s4)
        (show capDeb.toNat ≤ (Dex.read s4 d).totalCapital.toNat from c4.rd ▸ hCapDebLe)
      obtain ⟨rdA, _, _, _, wA⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hA
      obtain ⟨sB, hB, spB, cB⟩ := creditMarketFromLoser_exists f (c4.wD f (by decide) (by decide) (c4.rd ▸ rdA) wA)
        capDeb (u64_add_bound hBuf1 hIns (minU_le_left_toNat capDeb M2.insFronted))
        (u64_add_bound hBuf1 hTIns (minU_le_left_toNat capDeb M2.insFronted))
        (u64_add_bound hBuf2 hPool (sub_minU_le_left capDeb M2.insFronted))
        (u64_add_bound hBuf2 hRes (sub_minU_le_left capDeb M2.insFronted))
      exact ⟨sB, by
        simp only [capStep, hp, ↓reduceIte]
        exact bind_step hA hB, spB.trans (kSubU64At_sp hA), cB⟩
    · have eCap0 := u64_eq_zero_of_not_pos hp
      refine ⟨s4, by simp [capStep, hp], rfl, c4.cc ?_ ?_ rfl rfl⟩
      · cases D
        cases M
        simp [buf, waterfallD, creditedD, eCap0, minU_zero_left]
      · cases M
        simp [buf, waterfallM, creditedM, eCap0, minU_zero_left]
  refine ⟨s5, ?_, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩
  rw [sfl_eq_model, sflModel]
  exact bind_step h1 (bind_step (fieldRun PortfolioHeader.capital c1.rh)
    (bind_step h2 (bind_step (fieldRun Leg.lockedMm c2.rl)
      (bind_step h3 (bind_step h4 (bind_step h5 rfl))))))

/-! ### 3. General `syncLegMargins` and `settleAndRefreshLeg` Existence -/

/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := by
    have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
      rw [marginReqNat, ite_eq_right hne, hq1]
      rfl
    exact hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (hs1.trans hs2).mono (by omega),
    (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩
local macro "ctx_act " h:ident hsp:ident run:term : tactic => `(tactic| (
  refine afterAct $hsp $run fun _ _ $h $hsp => ?_
  try dsimp only
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

theorem syncLegMargins_rebal_exec {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s sA sB sC : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (act : Bool) (eff n0 n1 : UInt64) (hAct : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = act)
    (hEff : Core.Kernels.activeEffQty act L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff sA)
    (memA : MemStackOr s sA (fun _ => False))
    (hCm1 : Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm sA = .ok n0 sB)
    (memB : MemStackOr sA sB (fun _ => False))
    (hCm2 : Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm sB = .ok n1 sC)
    (memC : MemStackOr sB sC (fun _ => False)) {Q : Unit → SvmState → Prop}
    (hTotM : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      (if (act && decide (n0 < M.minMm)) = true then M.minMm else n0).toNat < 2 ^ 64)
    (hTotI : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      (if (act && decide (n1 < M.minMm)) = true then M.minMm else n1).toNat < 2 ^ 64)
    (k : ∀ (t : SvmState),
      let nM := if (act && decide (n0 < M.minMm)) = true then M.minMm else n0
      let nI := if (act && decide (n1 < M.minMm)) = true then M.minMm else n1
      Ctx s0 t d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } →
      t.stackSp = sC.stackSp →
      ExecAuto.ExecOk (let lp := Core.Kernels.legPtrAt p i
        if L.lockedMm > nM then do
          Leg.set_lockedMm lp nM
          let _ ← PortfolioHeader.sub_totalLockedMm p (L.lockedMm - nM)
          let _ ← PortfolioHeader.add_capital p (L.lockedMm - nM)
          pure ()
        else if nM > L.lockedMm then do
          let freeCap ← PortfolioHeader.get_capital p
          let topUp := if nM - L.lockedMm < freeCap then nM - L.lockedMm else freeCap
          if topUp > 0 then do
            PortfolioHeader.set_capital p (freeCap - topUp)
            let _ ← PortfolioHeader.add_totalLockedMm p topUp
            Leg.set_lockedMm lp (L.lockedMm + topUp)
          else pure ()
        else pure ()) t Q) :
    ExecAuto.ExecOk (Core.Kernels.syncLegMargins m p i curSlot) s Q := by
  have f := pf.leg hi
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Leg.cachedMm c.rl) (ExecAuto.ExecOk.bind_of_eq
    (fieldRun Leg.cachedIm c.rl) (ExecAuto.ExecOk.bind_of_eq (fieldRun Leg.side c.rl) (ExecAuto.ExecOk.bind_of_eq
    (fieldRun Leg.rawBasis c.rl) (ExecAuto.ExecOk.bind_of_eq (load_sideSel s m L.side Market.oiLongOff
      Market.oiShortOff M.oiLong M.oiShort (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm))
    (ExecAuto.ExecOk.bind_of_eq (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
      M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm))
    (ExecAuto.ExecOk.bind_of_eq (hAct ▸ hEff) ?_))))))
  have c := c.stackOnly f memA
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.markPrice c.rm) (ExecAuto.ExecOk.bind_of_eq
    (fieldRun Market.minMm c.rm) (ExecAuto.ExecOk.bind_of_eq (fieldRun Market.mmBps c.rm)
    (ExecAuto.ExecOk.bind_of_eq hCm1 ?_)))
  have c := c.stackOnly f memB
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.imBps c.rm) (ExecAuto.ExecOk.bind_of_eq hCm2 ?_)
  have c := c.stackOnly f memC
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun PortfolioHeader.totalMm c.rh)
    (ExecAuto.ExecOk.bind_of_eq (fieldRun PortfolioHeader.totalIm c.rh) ?_)
  rw [hAct]
  refine ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ sC hTotM)
    (ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ sC hTotI) ?_)
  have hsp : sC.stackSp = sC.stackSp := rfl
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.lastOracleSlot c.rm) ?_
  ctx_act h hsp ⟨(), _, rfl, rfl⟩
  exact ExecAuto.ExecOk.bind_of_eq (fieldRun Leg.lockedMm c.rl) (k _ c hsp)
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
